package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Constant.ZeroInit;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.BinaryInst;
import impl.ir.Instruction.BinaryInst.Op;
import impl.ir.Instruction.CastInst;
import impl.ir.Instruction.ExtractValueInst;
import impl.ir.Instruction.GetElementPtrInst;
import impl.ir.Instruction.ICmpInst;
import impl.ir.Instruction.ICmpInst.Pred;
import impl.ir.Instruction.InsertValueInst;
import impl.ir.Instruction.PhiInst;
import impl.ir.Instruction.SelectInst;
import impl.ir.Module;
import impl.ir.Type.IntType;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.List;

/**
 * 指令合并与代数化简 Pass（InstCombine & Reassociation）。
 *
 * 1. 优化动机：规范化运算次序、执行代数恒等变换与结合律合并、清理比较与布尔扩展链路、
 *    并合并多维数组嵌套 GEP 地址计算，精简 IR 并放大 GVN 命中率。
 * 2. 核心算法：函数内迭代窥孔变换直到不动点：
 *    - 可交换算符常量右置、ICmp 常量右置；
 *    - 加减乘除模位运算恒等化简（x+0, x-x, x*0, x*1, x*-1, x%1, x/1 等）与结合律常量折叠；
 *    - zext i1 -> i32 与 icmp ne/eq 0/1 消除，!(a < b) 谓词直接反转；
 *    - 链式 GEP 合并与 ExtractValue(InsertValue) 转发。
 * 3. 正确性边界：绝不化简可能触发除零或 INT_MIN / -1 陷阱的除模表达式（如 0 / y 仅当 y 为非零常量才折叠）；
 *    所有常量合并严格在目标整数位宽下回绕。
 * 4. 示例：icmp ne (zext i1 %c to i32), 0 -> 直接替换为 %c；gep a[i] + gep [j] -> 单条 gep a[i][j]。
 */
public final class InstCombinePass implements IRPass {

    @Override
    public String name() {
        return "InstCombine";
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
        boolean anyChanged = false;
        boolean changed;
        for (int round = 0; round < 8; round++) {
            changed = false;
            for (BasicBlock bb : new ArrayList<>(fn.getBlocks())) {
                for (Instruction inst : new ArrayList<>(bb.getInstructions())) {
                    if (inst.getParent() == null) continue;
                    Value replacement = simplifyInst(inst, bb);
                    if (replacement != null && replacement != inst) {
                        fn.replaceAllUsesWith(inst, replacement);
                        inst.removeFromParent();
                        changed = true;
                    } else if (inst.getParent() != null && canonicalizeInPlace(inst, bb, fn)) {
                        changed = true;
                    }
                }
            }
            anyChanged |= changed;
            if (!changed) break;
        }
        return anyChanged;
    }

    private boolean canonicalizeInPlace(Instruction inst, BasicBlock bb, Function fn) {
        // 1. 可交换二元运算常量右置
        if (inst instanceof BinaryInst bin && bin.getOp().isCommutative()) {
            if (bin.getLhs() instanceof ConstInt && !(bin.getRhs() instanceof ConstInt)) {
                Value l = bin.getLhs();
                Value r = bin.getRhs();
                bin.setOperand(0, r);
                bin.setOperand(1, l);
                return true;
            }
        }
        // 2. ICmp 常量右置（需要反转方向）
        if (inst instanceof ICmpInst icmp) {
            if (icmp.getLhs() instanceof ConstInt && !(icmp.getRhs() instanceof ConstInt)) {
                ICmpInst swapped = new ICmpInst(icmp.getPred().swap(), icmp.getRhs(), icmp.getLhs());
                bb.insertBefore(icmp, swapped);
                fn.replaceAllUsesWith(icmp, swapped);
                icmp.removeFromParent();
                return true;
            }
        }
        // 3. sub x, const -> add x, -const（促进加减连续常量结合）
        if (inst instanceof BinaryInst bin && bin.getOp() == Op.SUB
                && bin.getRhs() instanceof ConstInt c && bin.getType() instanceof IntType it) {
            BinaryInst add = new BinaryInst(Op.ADD, it, bin.getLhs(), ConstInt.of(it, -c.getValue()));
            bb.insertBefore(bin, add);
            fn.replaceAllUsesWith(bin, add);
            bin.removeFromParent();
            return true;
        }
        return false;
    }

    private Value simplifyInst(Instruction inst, BasicBlock bb) {
        if (inst instanceof BinaryInst bin) {
            return simplifyBinary(bin, bb);
        }
        if (inst instanceof ICmpInst icmp) {
            return simplifyICmp(icmp, bb);
        }
        if (inst instanceof CastInst cast) {
            return simplifyCast(cast);
        }
        if (inst instanceof SelectInst sel) {
            return simplifySelect(sel, bb);
        }
        if (inst instanceof GetElementPtrInst gep) {
            return simplifyGEP(gep, bb);
        }
        if (inst instanceof ExtractValueInst ext) {
            return simplifyExtractValue(ext);
        }
        return null;
    }

    private Value simplifyBinary(BinaryInst bin, BasicBlock bb) {
        Value lhs = bin.getLhs();
        Value rhs = bin.getRhs();
        Op op = bin.getOp();
        if (!(bin.getType() instanceof IntType it)) return null;

        if (lhs instanceof ConstInt lc && rhs instanceof ConstInt rc) {
            ConstInt folded = SCCPPass.evalBinaryConst(it, op, lc, rc);
            if (folded != null) return folded;
        }

        switch (op) {
            case ADD -> {
                if (rhs instanceof ConstInt c && c.isZero()) return lhs;
                if (lhs instanceof ConstInt c && c.isZero()) return rhs;
                // (x + c1) + c2 -> x + (c1 + c2)
                if (lhs instanceof BinaryInst inner && inner.getOp() == Op.ADD
                        && inner.getRhs() instanceof ConstInt c1 && rhs instanceof ConstInt c2) {
                    BinaryInst merged = new BinaryInst(Op.ADD, it, inner.getLhs(),
                            ConstInt.of(it, c1.getValue() + c2.getValue()));
                    bb.insertBefore(bin, merged);
                    return merged;
                }
                // (x - y) + y -> x
                if (lhs instanceof BinaryInst inner && inner.getOp() == Op.SUB && inner.getRhs().equals(rhs)) {
                    return inner.getLhs();
                }
                if (rhs instanceof BinaryInst inner && inner.getOp() == Op.SUB && inner.getRhs().equals(lhs)) {
                    return inner.getLhs();
                }
                // (0 - x) + y -> y - x
                if (lhs instanceof BinaryInst inner && inner.getOp() == Op.SUB
                        && inner.getLhs() instanceof ConstInt z && z.isZero()) {
                    BinaryInst sub = new BinaryInst(Op.SUB, it, rhs, inner.getRhs());
                    bb.insertBefore(bin, sub);
                    return sub;
                }
                // x + (0 - y) -> x - y
                if (rhs instanceof BinaryInst inner && inner.getOp() == Op.SUB
                        && inner.getLhs() instanceof ConstInt z && z.isZero()) {
                    BinaryInst sub = new BinaryInst(Op.SUB, it, lhs, inner.getRhs());
                    bb.insertBefore(bin, sub);
                    return sub;
                }
                // a * c1 + a * c2 -> a * (c1 + c2)
                if (lhs instanceof BinaryInst lMul && lMul.getOp() == Op.MUL && lMul.getRhs() instanceof ConstInt c1
                        && rhs instanceof BinaryInst rMul && rMul.getOp() == Op.MUL && rMul.getRhs() instanceof ConstInt c2
                        && lMul.getLhs().equals(rMul.getLhs())) {
                    BinaryInst mul = new BinaryInst(Op.MUL, it, lMul.getLhs(),
                            ConstInt.of(it, c1.getValue() + c2.getValue()));
                    bb.insertBefore(bin, mul);
                    return mul;
                }
                // a * c + a -> a * (c + 1)
                if (lhs instanceof BinaryInst lMul && lMul.getOp() == Op.MUL
                        && lMul.getRhs() instanceof ConstInt c1 && lMul.getLhs().equals(rhs)) {
                    BinaryInst mul = new BinaryInst(Op.MUL, it, rhs, ConstInt.of(it, c1.getValue() + 1));
                    bb.insertBefore(bin, mul);
                    return mul;
                }
            }
            case SUB -> {
                if (rhs instanceof ConstInt c && c.isZero()) return lhs;
                if (lhs.equals(rhs)) return ConstInt.of(it, 0);
                // 0 - (0 - x) -> x
                if (lhs instanceof ConstInt z && z.isZero()
                        && rhs instanceof BinaryInst inner && inner.getOp() == Op.SUB
                        && inner.getLhs() instanceof ConstInt z2 && z2.isZero()) {
                    return inner.getRhs();
                }
                // (x + y) - y -> x ; (x + y) - x -> y
                if (lhs instanceof BinaryInst inner && inner.getOp() == Op.ADD) {
                    if (inner.getRhs().equals(rhs)) return inner.getLhs();
                    if (inner.getLhs().equals(rhs)) return inner.getRhs();
                }
                // (x - y) - x -> -y
                if (lhs instanceof BinaryInst inner && inner.getOp() == Op.SUB && inner.getLhs().equals(rhs)) {
                    BinaryInst neg = new BinaryInst(Op.SUB, it, ConstInt.of(it, 0), inner.getRhs());
                    bb.insertBefore(bin, neg);
                    return neg;
                }
            }
            case MUL -> {
                if (rhs instanceof ConstInt c) {
                    long v = c.getValue();
                    if (v == 0) return ConstInt.of(it, 0);
                    if (v == 1) return lhs;
                    if (v == -1) {
                        BinaryInst neg = new BinaryInst(Op.SUB, it, ConstInt.of(it, 0), lhs);
                        bb.insertBefore(bin, neg);
                        return neg;
                    }
                    // (x * c1) * c2 -> x * (c1 * c2)
                    if (lhs instanceof BinaryInst inner && inner.getOp() == Op.MUL
                            && inner.getRhs() instanceof ConstInt c1) {
                        BinaryInst merged = new BinaryInst(Op.MUL, it, inner.getLhs(),
                                ConstInt.of(it, c1.getValue() * v));
                        bb.insertBefore(bin, merged);
                        return merged;
                    }
                }
                if (lhs instanceof ConstInt c && c.isZero()) return ConstInt.of(it, 0);
            }
            case SDIV -> {
                if (rhs instanceof ConstInt c) {
                    long v = c.getValue();
                    if (v == 1) return lhs;
                    if (v != 0 && lhs instanceof ConstInt lz && lz.isZero()) return ConstInt.of(it, 0);
                }
            }
            case SREM -> {
                if (rhs instanceof ConstInt c) {
                    long v = c.getValue();
                    if (v == 1 || v == -1) return ConstInt.of(it, 0);
                    if (v != 0 && lhs instanceof ConstInt lz && lz.isZero()) return ConstInt.of(it, 0);
                }
            }
            case AND -> {
                if (rhs instanceof ConstInt c) {
                    if (c.isZero()) return ConstInt.of(it, 0);
                    if (c.getValue() == -1L || (it == IntType.I1 && c.isOne())) return lhs;
                    if (lhs instanceof BinaryInst inner && inner.getOp() == Op.AND
                            && inner.getRhs() instanceof ConstInt c1) {
                        BinaryInst merged = new BinaryInst(Op.AND, it, inner.getLhs(),
                                ConstInt.of(it, c1.getValue() & c.getValue()));
                        bb.insertBefore(bin, merged);
                        return merged;
                    }
                }
                if (lhs.equals(rhs)) return lhs;
            }
            case OR -> {
                if (rhs instanceof ConstInt c) {
                    if (c.isZero()) return lhs;
                    if (c.getValue() == -1L || (it == IntType.I1 && c.isOne())) return rhs;
                    if (lhs instanceof BinaryInst inner && inner.getOp() == Op.OR
                            && inner.getRhs() instanceof ConstInt c1) {
                        BinaryInst merged = new BinaryInst(Op.OR, it, inner.getLhs(),
                                ConstInt.of(it, c1.getValue() | c.getValue()));
                        bb.insertBefore(bin, merged);
                        return merged;
                    }
                }
                if (lhs.equals(rhs)) return lhs;
            }
            case XOR -> {
                if (rhs instanceof ConstInt c) {
                    if (c.isZero()) return lhs;
                    if (lhs instanceof BinaryInst inner && inner.getOp() == Op.XOR
                            && inner.getRhs() instanceof ConstInt c1) {
                        BinaryInst merged = new BinaryInst(Op.XOR, it, inner.getLhs(),
                                ConstInt.of(it, c1.getValue() ^ c.getValue()));
                        bb.insertBefore(bin, merged);
                        return merged;
                    }
                }
                if (lhs.equals(rhs)) return ConstInt.of(it, 0);
            }
            case SHL, ASHR, LSHR -> {
                if (rhs instanceof ConstInt c && c.isZero()) return lhs;
            }
        }
        return null;
    }

    private Value simplifyICmp(ICmpInst icmp, BasicBlock bb) {
        if (icmp.getType() != IntType.I1) return null;
        Value lhs = icmp.getLhs();
        Value rhs = icmp.getRhs();
        Pred pred = icmp.getPred();

        if (lhs instanceof ConstInt lc && rhs instanceof ConstInt rc) {
            return ConstInt.i1(SCCPPass.evalICmp(pred, lc, rc));
        }

        if (lhs.equals(rhs)) {
            boolean res = switch (pred) {
                case EQ, SLE, SGE, ULE, UGE -> true;
                case NE, SLT, SGT, ULT, UGT -> false;
            };
            return ConstInt.i1(res);
        }

        // icmp ne/eq (zext i1 %b to i32), 0 / 1
        if (lhs instanceof CastInst cast && cast.getOp() == CastInst.Op.ZEXT
                && cast.getSrc().getType() == IntType.I1 && rhs instanceof ConstInt rc) {
            Value b = cast.getSrc();
            long rv = rc.getValue();
            if ((pred == Pred.NE && rv == 0) || (pred == Pred.EQ && rv == 1)) {
                return b;
            }
            if ((pred == Pred.EQ && rv == 0) || (pred == Pred.NE && rv == 1)) {
                if (b instanceof ICmpInst innerCmp) {
                    ICmpInst flipped = new ICmpInst(innerCmp.getPred().invert(), innerCmp.getLhs(), innerCmp.getRhs());
                    bb.insertBefore(icmp, flipped);
                    return flipped;
                }
                BinaryInst inv = new BinaryInst(Op.XOR, IntType.I1, b, ConstInt.i1(true));
                bb.insertBefore(icmp, inv);
                return inv;
            }
        }

        // icmp eq (xor i1 %b, true), true/false 等
        if (lhs instanceof BinaryInst bx && bx.getOp() == Op.XOR && bx.getType() == IntType.I1
                && bx.getRhs() instanceof ConstInt bc && bc.isOne() && rhs instanceof ConstInt rc) {
            if (pred == Pred.EQ) {
                return rc.isZero() ? bx.getLhs() : null;
            }
        }
        return null;
    }

    private Value simplifyCast(CastInst cast) {
        Value src = cast.getSrc();
        if (src instanceof ConstInt sc && cast.getType() instanceof IntType target) {
            return SCCPPass.evalCast(cast.getOp(), target, sc);
        }
        if (src.getType().equals(cast.getType())) {
            return src;
        }
        if (cast.getOp() == CastInst.Op.TRUNC && src instanceof CastInst inner
                && (inner.getOp() == CastInst.Op.SEXT || inner.getOp() == CastInst.Op.ZEXT)
                && inner.getSrc().getType().equals(cast.getType())) {
            return inner.getSrc();
        }
        return null;
    }

    private Value simplifySelect(SelectInst sel, BasicBlock bb) {
        if (sel.getCond() instanceof ConstInt c) {
            return c.isZero() ? sel.getFalseVal() : sel.getTrueVal();
        }
        if (sel.getTrueVal().equals(sel.getFalseVal())) {
            return sel.getTrueVal();
        }
        // 提取两臂公共的循环累加器：select(c, s+x, s-y) -> s+select(c, x, -y)。
        // 保持 i32 回绕语义，后续可并行归约不依赖 s 的项。
        if (sel.getType() == IntType.I32) {
            Value t = sel.getTrueVal(), f = sel.getFalseVal();
            for (Value arm : List.of(t, f)) {
                if (!(arm instanceof BinaryInst bin) || (bin.getOp() != Op.ADD && bin.getOp() != Op.SUB)) continue;
                for (Value acc : bin.getOperands()) {
                    if (!(acc instanceof PhiInst phi) || !phi.getOperands().contains(sel)) continue;
                    Value x = delta(t, phi), y = delta(f, phi);
                    if (x == null || y == null) continue;
                    if (x instanceof BinaryInst neg && neg.getParent() == null) bb.insertBefore(sel, neg);
                    if (y instanceof BinaryInst neg && neg.getParent() == null) bb.insertBefore(sel, neg);
                    SelectInst term = new SelectInst(sel.getCond(), x, y);
                    BinaryInst sum = new BinaryInst(Op.ADD, IntType.I32, acc, term);
                    bb.insertBefore(sel, term);
                    bb.insertBefore(sel, sum);
                    return sum;
                }
            }
        }
        if (sel.getType() == IntType.I1
                && sel.getTrueVal() instanceof ConstInt t && t.isOne()
                && sel.getFalseVal() instanceof ConstInt f && f.isZero()) {
            return sel.getCond();
        }
        return null;
    }

    private static Value delta(Value arm, PhiInst acc) {
        if (arm == acc) return ConstInt.i32(0);
        if (!(arm instanceof BinaryInst b)) return null;
        if (b.getOp() == Op.ADD) {
            if (b.getLhs() == acc) return b.getRhs();
            if (b.getRhs() == acc) return b.getLhs();
        }
        if (b.getOp() == Op.SUB && b.getLhs() == acc) {
            return new BinaryInst(Op.SUB, IntType.I32, ConstInt.i32(0), b.getRhs());
        }
        return null;
    }

    private Value simplifyGEP(GetElementPtrInst gep, BasicBlock bb) {
        if (gep.getBasePtr() instanceof GetElementPtrInst inner) {
            // 仅在同一基本块内合并 GEP 链，保留由 LICM 外提至外部块（如 preheader）的行基址 GEP
            if (inner.getParent() == bb
                    && gep.getNumIndices() >= 2
                    && gep.getIndex(0) instanceof ConstInt c0 && c0.isZero()
                    && inner.getResultPointeeType().equals(gep.getSourceType())) {
                List<Value> mergedIndices = new ArrayList<>(inner.getNumIndices() + gep.getNumIndices() - 1);
                for (int i = 0; i < inner.getNumIndices(); i++) {
                    mergedIndices.add(inner.getIndex(i));
                }
                for (int i = 1; i < gep.getNumIndices(); i++) {
                    mergedIndices.add(gep.getIndex(i));
                }
                GetElementPtrInst merged = new GetElementPtrInst(
                        inner.getSourceType(), gep.getResultPointeeType(), inner.getBasePtr(), mergedIndices);
                bb.insertBefore(gep, merged);
                return merged;
            }
        }
        return null;
    }

    private Value simplifyExtractValue(ExtractValueInst ext) {
        Value cur = ext.getAgg();
        List<Integer> targetPath = ext.getIndices();
        for (int depth = 0; depth < 32; depth++) {
            if (cur instanceof ZeroInit) {
                return ZeroInit.of(ext.getType());
            }
            if (cur instanceof InsertValueInst ins) {
                if (ins.getIndices().equals(targetPath)) {
                    return ins.getVal();
                }
                cur = ins.getAgg();
            } else {
                break;
            }
        }
        return null;
    }
}
