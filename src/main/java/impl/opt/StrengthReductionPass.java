package impl.opt;

import impl.analysis.ValueRangeAnalysis;
import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.BinaryInst;
import impl.ir.Instruction.BinaryInst.Op;
import impl.ir.Instruction.CallInst;
import impl.ir.Instruction.CastInst;
import impl.ir.Instruction.ICmpInst;
import impl.ir.Instruction.ICmpInst.Pred;
import impl.ir.Instruction.SelectInst;
import impl.ir.Module;
import impl.ir.Type.IntType;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * 算术强度削弱与幂运算特化 Pass（Strength Reduction）。
 *
 * 1. 优化动机：在 clang -O0 下，LLVM FastISel 不做除模强度削弱，常量 sdiv/srem 会直接生成
 *    20-90 周期的硬件 idiv 指令；同时常数指数的 @__spl_pow 会产生跨函数调用开销。
 * 2. 核心算法：
 *    - 乘 2^k 转为左移 shl（含 -2^k）；
 *    - 常量 2^k 除/模：若值域分析证明被除数非负直接转 lshr / and（1 周期），否则采用无分支符号偏置移位；
 *    - 任意非 2 的幂常量 |C| >= 3 除/模：采用 Granlund–Montgomery 魔数算法，扩展至 i64 乘无符号 32 位魔数
 *      M_u 后算术右移 32+s，再视非负性决定是否加符号位修正（余数化为 x - q * |C|）；
 *    - @__spl_pow(a, b) 特化：常数指数展开为 O(log b) 乘法链，常数底数 0/1/-1/2 转为移位或 select。
 * 3. 正确性边界：有符号除 2^k 必须向零截断，负数绝不可直接 ashr；魔数计算严格覆盖全部 32 位 int（含 INT_MIN）；
 *    __spl_pow 特化严格遵循 b < 0 -> 0、0^0 -> 1 与 2^b 在 b >= 32 时溢出归零的语义。
 * 4. 示例：x % 10 -> i64 乘魔数 0x66666667 + 右移 34 + 符号修正 + x - q*10，彻底消除 idiv。
 */
public final class StrengthReductionPass implements IRPass {
    private final boolean earlyCheapOnly;

    public StrengthReductionPass() {
        this(false);
    }

    public StrengthReductionPass(boolean earlyCheapOnly) {
        this.earlyCheapOnly = earlyCheapOnly;
    }

    @Override
    public String name() {
        return earlyCheapOnly ? "EarlyStrengthReduction" : "StrengthReduction";
    }

    @Override
    public boolean run(Module module) {
        boolean anyChanged = false;
        for (Function fn : module.getFunctions()) {
            if (!fn.isDeclaration()) {
                anyChanged |= runOnFunction(fn);
            }
        }
        return anyChanged;
    }

    private boolean runOnFunction(Function fn) {
        ValueRangeAnalysis vra = new ValueRangeAnalysis(fn);
        boolean changed = false;
        Map<Value, Set<Instruction>> uses = earlyCheapOnly ? fn.buildUseMap() : Map.of();

        for (BasicBlock bb : new ArrayList<>(fn.getBlocks())) {
            for (Instruction inst : new ArrayList<>(bb.getInstructions())) {
                if (inst.getParent() == null) continue;
                if (inst instanceof BinaryInst bin && bin.getType() == IntType.I32) {
                    if (bin.getOp() == Op.SREM && reduceDivisibility(bin, uses.get(bin), fn)) {
                        changed = true;
                        continue;
                    }
                    changed |= reduceBinary(bin, bb, fn, vra);
                } else if (inst instanceof CallInst call && "__spl_pow".equals(call.getCallee().getName())) {
                    changed |= reducePow(call, bb, fn);
                }
            }
        }
        return changed;
    }

    /** 当余数仅用来判断整除时，不必先求商再乘回去，负数也适用。 */
    private static boolean reduceDivisibility(BinaryInst rem, Set<Instruction> users, Function fn) {
        if (users == null || users.size() != 1 || !(rem.getRhs() instanceof ConstInt divisor)
                || !(users.iterator().next() instanceof ICmpInst cmp)
                || (cmp.getPred() != Pred.EQ && cmp.getPred() != Pred.NE)
                || cmp.getLhs() != rem || !(cmp.getRhs() instanceof ConstInt zero && zero.isZero())) return false;
        int d = Math.abs(divisor.getI32());
        if (d <= 1) return false;
        int shift = Integer.numberOfTrailingZeros(d);
        int odd = d >>> shift;
        BasicBlock bb = cmp.getParent();
        ICmpInst test;
        if (odd == 1) {
            BinaryInst low = new BinaryInst(Op.AND, IntType.I32, rem.getLhs(), ConstInt.i32(d - 1));
            bb.insertBefore(cmp, low);
            test = new ICmpInst(cmp.getPred(), low, zero);
        } else {
            // d = odd * 2^shift。牛顿迭代求 odd 在模 2^32 下的逆，每轮正确位数翻倍。
            int inverse = 1;
            for (int i = 0; i < 5; i++) inverse *= 2 - odd * inverse;
            int limit = Integer.MAX_VALUE / d;
            BinaryInst scaled = new BinaryInst(Op.MUL, IntType.I32, rem.getLhs(), ConstInt.i32(inverse));
            BinaryInst biased = new BinaryInst(Op.ADD, IntType.I32, scaled, ConstInt.i32(limit << shift));
            bb.insertBefore(cmp, scaled);
            bb.insertBefore(cmp, biased);
            // 合法倍数 k*d 恰好映射为 (k+limit)<<shift。旋转把不为零的低位送到范围外。
            Value value = biased;
            if (shift != 0) {
                BinaryInst lo = new BinaryInst(Op.LSHR, IntType.I32, biased, ConstInt.i32(shift));
                BinaryInst hi = new BinaryInst(Op.SHL, IntType.I32, biased, ConstInt.i32(32 - shift));
                BinaryInst rotated = new BinaryInst(Op.OR, IntType.I32, lo, hi);
                bb.insertBefore(cmp, lo);
                bb.insertBefore(cmp, hi);
                bb.insertBefore(cmp, rotated);
                value = rotated;
            }
            test = new ICmpInst(cmp.getPred() == Pred.EQ ? Pred.ULE : Pred.UGT, value, ConstInt.i32(2 * limit));
        }
        bb.insertBefore(cmp, test);
        fn.replaceAllUsesWith(cmp, test);
        cmp.removeFromParent();
        rem.removeFromParent();
        return true;
    }

    private boolean reduceBinary(BinaryInst bin, BasicBlock bb, Function fn, ValueRangeAnalysis vra) {
        Value lhs = bin.getLhs();
        Value rhs = bin.getRhs();
        if (!(rhs instanceof ConstInt rc)) return false;
        int c = rc.getI32();
        Op op = bin.getOp();

        if (op == Op.MUL) {
            if (c > 0 && isPowerOfTwo(c)) {
                int k = Integer.numberOfTrailingZeros(c);
                if (k >= 1 && k <= 30) {
                    BinaryInst shl = new BinaryInst(Op.SHL, IntType.I32, lhs, ConstInt.i32(k));
                    bb.insertBefore(bin, shl);
                    fn.replaceAllUsesWith(bin, shl);
                    bin.removeFromParent();
                    return true;
                }
            } else if (c < 0 && c != Integer.MIN_VALUE && isPowerOfTwo(-c)) {
                int k = Integer.numberOfTrailingZeros(-c);
                if (k >= 1 && k <= 30) {
                    BinaryInst shl = new BinaryInst(Op.SHL, IntType.I32, lhs, ConstInt.i32(k));
                    BinaryInst neg = new BinaryInst(Op.SUB, IntType.I32, ConstInt.i32(0), shl);
                    bb.insertBefore(bin, shl);
                    bb.insertBefore(bin, neg);
                    fn.replaceAllUsesWith(bin, neg);
                    bin.removeFromParent();
                    return true;
                }
            }
            return false;
        }

        if (op != Op.SDIV && op != Op.SREM) return false;
        if (c == 0 || c == 1 || c == -1) return false;

        // 特殊边界 c == Integer.MIN_VALUE (-2^31)
        if (c == Integer.MIN_VALUE) {
            if (op == Op.SDIV) {
                ICmpInst eqMin = new ICmpInst(Pred.EQ, lhs, ConstInt.i32(Integer.MIN_VALUE));
                CastInst res = new CastInst(CastInst.Op.ZEXT, IntType.I32, eqMin);
                bb.insertBefore(bin, eqMin);
                bb.insertBefore(bin, res);
                fn.replaceAllUsesWith(bin, res);
                bin.removeFromParent();
                return true;
            } else {
                ICmpInst eqMin = new ICmpInst(Pred.EQ, lhs, ConstInt.i32(Integer.MIN_VALUE));
                SelectInst res = new SelectInst(eqMin, ConstInt.i32(0), lhs);
                bb.insertBefore(bin, eqMin);
                bb.insertBefore(bin, res);
                fn.replaceAllUsesWith(bin, res);
                bin.removeFromParent();
                return true;
            }
        }

        int absC = Math.abs(c);
        boolean nonNeg = vra.isNonNegative(lhs);

        // 1. 2 的幂常量除法 / 取模
        if (isPowerOfTwo(absC)) {
            int k = Integer.numberOfTrailingZeros(absC);
            if (nonNeg) {
                if (op == Op.SDIV) {
                    BinaryInst qPos = new BinaryInst(Op.LSHR, IntType.I32, lhs, ConstInt.i32(k));
                    bb.insertBefore(bin, qPos);
                    Value res = qPos;
                    if (c < 0) {
                        BinaryInst neg = new BinaryInst(Op.SUB, IntType.I32, ConstInt.i32(0), qPos);
                        bb.insertBefore(bin, neg);
                        res = neg;
                    }
                    fn.replaceAllUsesWith(bin, res);
                    bin.removeFromParent();
                    return true;
                } else {
                    BinaryInst rem = new BinaryInst(Op.AND, IntType.I32, lhs, ConstInt.i32(absC - 1));
                    bb.insertBefore(bin, rem);
                    fn.replaceAllUsesWith(bin, rem);
                    bin.removeFromParent();
                    return true;
                }
            }
            if (earlyCheapOnly) {
                return false;
            }
            // 一般有符号数：无分支偏置移位
            BinaryInst sign = new BinaryInst(Op.ASHR, IntType.I32, lhs, ConstInt.i32(31));
            BinaryInst bias = new BinaryInst(Op.LSHR, IntType.I32, sign, ConstInt.i32(32 - k));
            BinaryInst adjusted = new BinaryInst(Op.ADD, IntType.I32, lhs, bias);
            BinaryInst qPos = new BinaryInst(Op.ASHR, IntType.I32, adjusted, ConstInt.i32(k));
            bb.insertBefore(bin, sign);
            bb.insertBefore(bin, bias);
            bb.insertBefore(bin, adjusted);
            bb.insertBefore(bin, qPos);

            if (op == Op.SDIV) {
                Value res = qPos;
                if (c < 0) {
                    BinaryInst neg = new BinaryInst(Op.SUB, IntType.I32, ConstInt.i32(0), qPos);
                    bb.insertBefore(bin, neg);
                    res = neg;
                }
                fn.replaceAllUsesWith(bin, res);
                bin.removeFromParent();
                return true;
            } else {
                BinaryInst prod = new BinaryInst(Op.SHL, IntType.I32, qPos, ConstInt.i32(k));
                BinaryInst rem = new BinaryInst(Op.SUB, IntType.I32, lhs, prod);
                bb.insertBefore(bin, prod);
                bb.insertBefore(bin, rem);
                fn.replaceAllUsesWith(bin, rem);
                bin.removeFromParent();
                return true;
            }
        }

        // 2. 任意非 2 的幂常量 |C| >= 3：Granlund-Montgomery 64 位无符号魔数乘法（仅在末尾阶段展开）
        if (earlyCheapOnly) {
            return false;
        }
        long[] ms = computeMagicUnsigned32(absC);
        long magicU = ms[0];
        int shift = (int) ms[1];
        if (magicU <= 0 || magicU >= (1L << 32) || shift < 0 || shift > 31) {
            return false;
        }

        CastInst x64 = new CastInst(CastInst.Op.SEXT, IntType.I64, lhs);
        BinaryInst prod = new BinaryInst(Op.MUL, IntType.I64, x64, ConstInt.i64(magicU));
        BinaryInst q64 = new BinaryInst(Op.ASHR, IntType.I64, prod, ConstInt.i64(32L + shift));
        CastInst q0 = new CastInst(CastInst.Op.TRUNC, IntType.I32, q64);
        bb.insertBefore(bin, x64);
        bb.insertBefore(bin, prod);
        bb.insertBefore(bin, q64);
        bb.insertBefore(bin, q0);

        Value qPos = q0;
        if (!nonNeg) {
            // 校正位只取决于被除数符号，可和高位乘法并行。
            BinaryInst qSign = new BinaryInst(Op.LSHR, IntType.I32, lhs, ConstInt.i32(31));
            BinaryInst qFixed = new BinaryInst(Op.ADD, IntType.I32, q0, qSign);
            bb.insertBefore(bin, qSign);
            bb.insertBefore(bin, qFixed);
            qPos = qFixed;
        }

        if (op == Op.SDIV) {
            Value res = qPos;
            if (c < 0) {
                BinaryInst neg = new BinaryInst(Op.SUB, IntType.I32, ConstInt.i32(0), qPos);
                bb.insertBefore(bin, neg);
                res = neg;
            }
            fn.replaceAllUsesWith(bin, res);
            bin.removeFromParent();
            return true;
        } else {
            BinaryInst qMulC = new BinaryInst(Op.MUL, IntType.I32, qPos, ConstInt.i32(absC));
            BinaryInst rem = new BinaryInst(Op.SUB, IntType.I32, lhs, qMulC);
            bb.insertBefore(bin, qMulC);
            bb.insertBefore(bin, rem);
            fn.replaceAllUsesWith(bin, rem);
            bin.removeFromParent();
            return true;
        }
    }

    private boolean reducePow(CallInst call, BasicBlock bb, Function fn) {
        Value base = call.getArg(0);
        Value exp = call.getArg(1);

        if (base instanceof ConstInt bc && exp instanceof ConstInt ec) {
            ConstInt folded = ConstInt.i32(SCCPPass.evalSplPow(bc.getI32(), ec.getI32()));
            fn.replaceAllUsesWith(call, folded);
            call.removeFromParent();
            return true;
        }

        if (exp instanceof ConstInt ec) {
            int e = ec.getI32();
            if (e < 0) {
                fn.replaceAllUsesWith(call, ConstInt.i32(0));
                call.removeFromParent();
                return true;
            }
            if (e == 0) {
                fn.replaceAllUsesWith(call, ConstInt.i32(1));
                call.removeFromParent();
                return true;
            }
            if (e == 1) {
                fn.replaceAllUsesWith(call, base);
                call.removeFromParent();
                return true;
            }
            int maxPow = earlyCheapOnly ? 8 : 64;
            if (e <= maxPow) {
                // 内联最优二进制幂乘法链
                Value result = null;
                Value curPow = base;
                int k = e;
                while (k != 0) {
                    if ((k & 1) != 0) {
                        if (result == null) {
                            result = curPow;
                        } else {
                            BinaryInst mulRes = new BinaryInst(Op.MUL, IntType.I32, result, curPow);
                            bb.insertBefore(call, mulRes);
                            result = mulRes;
                        }
                    }
                    k >>>= 1;
                    if (k != 0) {
                        BinaryInst sq = new BinaryInst(Op.MUL, IntType.I32, curPow, curPow);
                        bb.insertBefore(call, sq);
                        curPow = sq;
                    }
                }
                fn.replaceAllUsesWith(call, result);
                call.removeFromParent();
                return true;
            }
        }

        if (earlyCheapOnly) {
            if (base instanceof ConstInt bc) {
                int a = bc.getI32();
                if (a == 1) {
                    ICmpInst nonNeg = new ICmpInst(Pred.SGE, exp, ConstInt.i32(0));
                    CastInst res = new CastInst(CastInst.Op.ZEXT, IntType.I32, nonNeg);
                    bb.insertBefore(call, nonNeg);
                    bb.insertBefore(call, res);
                    fn.replaceAllUsesWith(call, res);
                    call.removeFromParent();
                    return true;
                }
                if (a == 0) {
                    ICmpInst isZero = new ICmpInst(Pred.EQ, exp, ConstInt.i32(0));
                    CastInst res = new CastInst(CastInst.Op.ZEXT, IntType.I32, isZero);
                    bb.insertBefore(call, isZero);
                    bb.insertBefore(call, res);
                    fn.replaceAllUsesWith(call, res);
                    call.removeFromParent();
                    return true;
                }
            }
            return false;
        }

        if (base instanceof ConstInt bc) {
            int a = bc.getI32();
            if (a == 1) {
                ICmpInst nonNeg = new ICmpInst(Pred.SGE, exp, ConstInt.i32(0));
                CastInst res = new CastInst(CastInst.Op.ZEXT, IntType.I32, nonNeg);
                bb.insertBefore(call, nonNeg);
                bb.insertBefore(call, res);
                fn.replaceAllUsesWith(call, res);
                call.removeFromParent();
                return true;
            }
            if (a == 0) {
                ICmpInst isZero = new ICmpInst(Pred.EQ, exp, ConstInt.i32(0));
                CastInst res = new CastInst(CastInst.Op.ZEXT, IntType.I32, isZero);
                bb.insertBefore(call, isZero);
                bb.insertBefore(call, res);
                fn.replaceAllUsesWith(call, res);
                call.removeFromParent();
                return true;
            }
            if (a == 2) {
                // 若 0 <= exp < 32（即 (unsigned)exp < 32），结果是 1 << exp，否则为 0
                ICmpInst inRange = new ICmpInst(Pred.ULT, exp, ConstInt.i32(32));
                BinaryInst shl = new BinaryInst(Op.SHL, IntType.I32, ConstInt.i32(1), exp);
                SelectInst res = new SelectInst(inRange, shl, ConstInt.i32(0));
                bb.insertBefore(call, inRange);
                bb.insertBefore(call, shl);
                bb.insertBefore(call, res);
                fn.replaceAllUsesWith(call, res);
                call.removeFromParent();
                return true;
            }
            if (a == -1) {
                ICmpInst negExp = new ICmpInst(Pred.SLT, exp, ConstInt.i32(0));
                BinaryInst oddBit = new BinaryInst(Op.AND, IntType.I32, exp, ConstInt.i32(1));
                ICmpInst isOdd = new ICmpInst(Pred.NE, oddBit, ConstInt.i32(0));
                SelectInst signVal = new SelectInst(isOdd, ConstInt.i32(-1), ConstInt.i32(1));
                SelectInst res = new SelectInst(negExp, ConstInt.i32(0), signVal);
                bb.insertBefore(call, negExp);
                bb.insertBefore(call, oddBit);
                bb.insertBefore(call, isOdd);
                bb.insertBefore(call, signVal);
                bb.insertBefore(call, res);
                fn.replaceAllUsesWith(call, res);
                call.removeFromParent();
                return true;
            }
        }
        return false;
    }

    private static boolean isPowerOfTwo(int n) {
        return n > 0 && (n & (n - 1)) == 0;
    }

    /**
     * Hacker's Delight (Ch.10 Fig 10-1) 计算有符号 32 位正除数 ad >= 3 的无符号 32 位魔数 M_u 与移位量 s：
     * 满足对所有 32 位整数 x，floor(x * M_u / 2^(32+s)) 经零向修正后精确等于 x / ad。
     */
    public static long[] computeMagicUnsigned32(int ad) {
        long d = ad;
        long two31 = 1L << 31;
        long anc = two31 - 1L - Long.remainderUnsigned(two31, d);
        int p = 31;
        long q1 = Long.divideUnsigned(two31, anc);
        long r1 = two31 - q1 * anc;
        long q2 = Long.divideUnsigned(two31, d);
        long r2 = two31 - q2 * d;
        long delta;
        do {
            p++;
            q1 *= 2;
            r1 *= 2;
            if (Long.compareUnsigned(r1, anc) >= 0) {
                q1++;
                r1 -= anc;
            }
            q2 *= 2;
            r2 *= 2;
            if (Long.compareUnsigned(r2, d) >= 0) {
                q2++;
                r2 -= d;
            }
            delta = d - r2;
        } while (Long.compareUnsigned(q1, delta) < 0 || (q1 == delta && r1 == 0));

        long magicU = q2 + 1L;
        int shift = p - 32;
        return new long[] { magicU, shift };
    }
}
