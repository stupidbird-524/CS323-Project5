package impl.opt;

import impl.analysis.AliasAnalysis;
import impl.analysis.AliasAnalysis.AliasResult;
import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Constant.IntVector;
import impl.ir.Constant.ZeroInit;
import impl.ir.Instruction;
import impl.ir.Instruction.BinaryInst;
import impl.ir.Instruction.BinaryInst.Op;
import impl.ir.Instruction.CastInst;
import impl.ir.Instruction.ExtractElementInst;
import impl.ir.Instruction.GetElementPtrInst;
import impl.ir.Instruction.ICmpInst;
import impl.ir.Instruction.InsertElementInst;
import impl.ir.Instruction.LoadInst;
import impl.ir.Instruction.PhiInst;
import impl.ir.Instruction.SelectInst;
import impl.ir.Instruction.ShuffleInst;
import impl.ir.Instruction.StoreInst;
import impl.ir.Type.ArrayType;
import impl.ir.Type.IntType;
import impl.ir.Type.VectorType;
import impl.ir.Value;
import impl.opt.LoopUnrollPass.ReductionPhi;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * 单块、步长 +1 的 i32 循环向量化。与 LoopUnroll 共用 i64 行程计算、标量尾部和出口 Phi。
 * 支持 a[i] 读写及受限的只读累加 a[i+1]（步长 +1、有符号严格小于上界、单加法归约）；
 * 先完整验证依赖再生成 IR；不满足条件时由展开器继续处理原标量循环。
 */
final class LoopVectorizer {
    private static final VectorType VEC = VectorType.I32X4;
    private static final int WIDTH = 4;
    private final PhiInst iv;
    private final List<Instruction> body;
    private final List<ReductionPhi> sums;
    private final Set<Value> shiftedIndices;
    private final boolean needsIndices;
    private final Map<Value, Value> broadcasts = new HashMap<>();

    private LoopVectorizer(PhiInst iv, List<Instruction> body, List<ReductionPhi> sums,
                           Set<Value> shiftedIndices, boolean needsIndices) {
        this.iv = iv;
        this.body = body;
        this.sums = sums;
        this.shiftedIndices = shiftedIndices;
        this.needsIndices = needsIndices;
    }

    static LoopVectorizer analyze(BasicBlock bb, List<Instruction> insts, PhiInst iv, BinaryInst step,
                                  ICmpInst cmp, Map<PhiInst, ReductionPhi> reductions,
                                  Map<Value, Set<Instruction>> uses) {
        if (bb.getPhis().size() != 1 + reductions.size() || reductions.size() > 2) return null;
        List<ReductionPhi> sums = new ArrayList<>();
        for (PhiInst phi : bb.getPhis()) {
            if (phi == iv) continue;
            ReductionPhi r = reductions.get(phi);
            if (r == null || r.scale() != null || (r.op() != Op.ADD && r.op() != Op.SUB)) return null;
            sums.add(r);
        }

        Set<Value> shiftedIndices = new HashSet<>();
        Set<Instruction> shiftedGeps = new HashSet<>();
        for (Instruction inst : insts) {
            if (!(inst instanceof GetElementPtrInst g)) continue;
            if (!contiguousBase(g, iv)) return null;
            Value idx = g.getIndex(1);
            if (idx == iv) continue;
            if (!isPlusOneAdd(idx, iv, bb)) return null;
            shiftedIndices.add(idx);
            shiftedGeps.add(g);
        }

        if (shiftedIndices.isEmpty()) {
            if (uses.getOrDefault(step, Set.of()).stream().anyMatch(u -> u.getParent() == bb && u != iv && u != cmp)) {
                return null;
            }
        } else {
            // 偏移 a[i+1] 路径限步长 +1、严格有符号小于上界、单个 i32 加法归约，且步进值只用于已检查的 GEP 末维下标
            if (!isPlusOneAdd(step, iv, bb) || !isSignedLessThan(cmp, step)) return null;
            if (sums.size() != 1 || sums.get(0).op() != Op.ADD || sums.get(0).scale() != null) return null;
            for (Instruction u : uses.getOrDefault(step, Set.of())) {
                if (u.getParent() == bb && u != iv && u != cmp && !shiftedGeps.contains(u)) {
                    return null;
                }
            }
            for (Value idx : shiftedIndices) {
                if (idx == step) continue;
                for (Instruction u : uses.getOrDefault(idx, Set.of())) {
                    if (u.getParent() != bb || !shiftedGeps.contains(u)) {
                        return null;
                    }
                }
            }
        }

        List<Instruction> body = new ArrayList<>();
        List<Value> reads = new ArrayList<>();
        Value write = null;
        boolean needsIndices = false;
        for (Instruction inst : insts) {
            if (inst == step || inst == cmp || shiftedIndices.contains(inst)) continue;
            if (!(inst instanceof GetElementPtrInst) && inst.getOperands().contains(iv)) needsIndices = true;
            if (sums.stream().anyMatch(r -> inst == r.updateBin())) continue;
            // 除步进值和归约值外，不能有标量结果需要从最后一轮带到循环外。
            if (uses.getOrDefault(inst, Set.of()).stream().anyMatch(u -> u.getParent() != bb)) return null;
            if (inst instanceof GetElementPtrInst g) {
                // 已在上方完整检查连续性与下标约束
            } else if (inst instanceof LoadInst l) {
                if (l.getType() != IntType.I32 || !localAddress(l.getPtr(), bb)) return null;
                reads.add(l.getPtr());
            } else if (inst instanceof StoreInst s) {
                if (!shiftedIndices.isEmpty()) return null;
                if (write != null || s.getVal().getType() != IntType.I32 || !localAddress(s.getPtr(), bb)) return null;
                write = s.getPtr();
            } else if (inst instanceof BinaryInst b) {
                if (b.getType() != IntType.I32 || b.getOp().mayTrap()) return null;
                if ((b.getOp() == Op.SHL || b.getOp() == Op.ASHR || b.getOp() == Op.LSHR)
                        && !(b.getRhs() instanceof ConstInt)) return null;
            } else if (inst instanceof ICmpInst c) {
                if (c.getLhs().getType() != IntType.I32) return null;
            } else if (inst instanceof SelectInst s) {
                if (s.getType() != IntType.I32) return null;
            } else if (inst instanceof CastInst c) {
                if (c.getOp() != CastInst.Op.ZEXT || c.getType() != IntType.I32
                        || !(c.getSrc() instanceof ICmpInst test) || test.getParent() != bb) return null;
            } else {
                return null;
            }
            body.add(inst);
        }
        if (write == null && sums.isEmpty()) return null;
        if (write != null && !reads.isEmpty()) {
            AliasAnalysis aa = new AliasAnalysis(bb.getParent());
            for (Value read : reads) {
                // 同一条 GEP 表示同一轮的原地读写。其余要求底层对象互斥，
                // 仅证明单轮两个地址不同不足以排除跨轮依赖。
                if (read != write && aa.alias(AliasAnalysis.underlyingObject(read),
                        AliasAnalysis.underlyingObject(write)) != AliasResult.NO_ALIAS) return null;
            }
        }
        return new LoopVectorizer(iv, body, sums, shiftedIndices, needsIndices);
    }

    private static boolean localAddress(Value ptr, BasicBlock bb) {
        return ptr instanceof GetElementPtrInst g && g.getParent() == bb;
    }

    private static boolean contiguousBase(GetElementPtrInst g, PhiInst iv) {
        // 多维数组的行基址由 LICM 外提；拒绝跨行与循环内基址变化。
        return g.getSourceType() instanceof ArrayType a && a.element() == IntType.I32
                && g.getNumIndices() == 2 && g.getIndex(0) instanceof ConstInt zero && zero.isZero()
                && !(g.getBasePtr() instanceof Instruction p && p.getParent() == iv.getParent());
    }

    private static boolean isPlusOneAdd(Value v, PhiInst iv, BasicBlock bb) {
        if (!(v instanceof BinaryInst b) || b.getParent() != bb
                || b.getOp() != Op.ADD || b.getType() != IntType.I32) {
            return false;
        }
        return (b.getLhs() == iv && b.getRhs() instanceof ConstInt cr && cr.isOne())
                || (b.getRhs() == iv && b.getLhs() instanceof ConstInt cl && cl.isOne());
    }

    private static boolean isSignedLessThan(ICmpInst cmp, BinaryInst step) {
        return (cmp.getLhs() == step && cmp.getPred() == ICmpInst.Pred.SLT)
                || (cmp.getRhs() == step && cmp.getPred() == ICmpInst.Pred.SGT);
    }

    int factor() {
        // 每次回边处理 2 或 4 组，摊薄 -O0 后端的跨块栈读写。
        return body.size() <= 10 ? WIDTH * 4 : WIDTH * 2;
    }

    void emit(BasicBlock oldPre, BasicBlock pre, BasicBlock main, BasicBlock exit,
              Map<PhiInst, Value> results) {
        Value start = iv.getIncomingValueForBlock(oldPre);
        PhiInst index = new PhiInst(IntType.I32);
        index.addIncoming(pre, start);
        main.addInst(index);
        PhiInst indices = null;
        if (needsIndices) {
            indices = new PhiInst(VEC);
            Value first = new IntVector(0, 1, 2, 3);
            if (!(start instanceof ConstInt c && c.isZero())) {
                first = bin(pre, Op.ADD, broadcast(pre, start), first);
            }
            indices.addIncoming(pre, first);
            main.addInst(indices);
        }

        Map<Value, Value> gepRemap = new HashMap<>();
        gepRemap.put(iv, index);
        if (!shiftedIndices.isEmpty()) {
            Value shiftedIndex = bin(main, Op.ADD, index, ConstInt.i32(1));
            for (Value s : shiftedIndices) {
                gepRemap.put(s, shiftedIndex);
            }
        }

        Map<ReductionPhi, List<Value>> terms = new HashMap<>();
        for (ReductionPhi r : sums) terms.put(r, new ArrayList<>());
        Map<Value, Value> bases = new HashMap<>();
        for (int k = 0; k < factor(); k += WIDTH) {
            Map<Value, Value> values = new HashMap<>();
            if (needsIndices) values.put(iv, k == 0 ? indices : bin(main, Op.ADD, indices, IntVector.splat(k)));
            for (Instruction inst : body) {
                Instruction wide;
                if (inst instanceof GetElementPtrInst g) {
                    if (k == 0) {
                        wide = g.cloneWithRemap(gepRemap, null);
                        bases.put(g, wide);
                    } else {
                        wide = new GetElementPtrInst(IntType.I32, IntType.I32, bases.get(g), List.of(ConstInt.i32(k)));
                    }
                } else if (inst instanceof LoadInst load) {
                    wide = new LoadInst(VEC, values.get(load.getPtr()));
                } else if (inst instanceof StoreInst store) {
                    wide = new StoreInst(vector(pre, values, store.getVal()), values.get(store.getPtr()));
                } else if (inst instanceof BinaryInst b) {
                    wide = new BinaryInst(b.getOp(), VEC, vector(pre, values, b.getLhs()), vector(pre, values, b.getRhs()));
                } else if (inst instanceof ICmpInst c) {
                    wide = new ICmpInst(c.getPred(), vector(pre, values, c.getLhs()), vector(pre, values, c.getRhs()));
                } else if (inst instanceof SelectInst s) {
                    wide = new SelectInst(values.getOrDefault(s.getCond(), s.getCond()),
                            vector(pre, values, s.getTrueVal()), vector(pre, values, s.getFalseVal()));
                } else {
                    wide = new CastInst(CastInst.Op.ZEXT, VEC, values.get(inst.getOperand(0)));
                }
                main.addInst(wide);
                values.put(inst, wide);
            }
            for (ReductionPhi r : sums) terms.get(r).add(vector(pre, values, r.termExpr()));
        }

        for (ReductionPhi r : sums) {
            PhiInst acc = new PhiInst(VEC);
            main.addFirst(acc);
            acc.addIncoming(pre, ZeroInit.of(VEC));
            List<Value> parts = terms.get(r);
            Value total = bin(main, Op.ADD, parts.get(0), parts.get(1));
            if (parts.size() == 4) {
                total = bin(main, Op.ADD, total, bin(main, Op.ADD, parts.get(2), parts.get(3)));
            }
            Value next = bin(main, Op.ADD, acc, total);
            acc.addIncoming(main, next);
            // 水平归约和初值合并只在退出时做一次。i32 加减均按模 2^32 计算。
            Value high = append(exit, new ShuffleInst(next, new IntVector(2, 3, 0, 1)));
            Value pairs = bin(exit, Op.ADD, next, high);
            Value lo = append(exit, new ExtractElementInst(pairs, 0));
            Value hi = append(exit, new ExtractElementInst(pairs, 1));
            Value sum = bin(exit, Op.ADD, lo, hi);
            results.put(r.phi(), bin(exit, r.op(), r.phi().getIncomingValueForBlock(oldPre), sum));
        }
        if (needsIndices) indices.addIncoming(main, bin(main, Op.ADD, indices, IntVector.splat(factor())));
        Value next = bin(main, Op.ADD, index, ConstInt.i32(factor()));
        index.addIncoming(main, next);
        results.put(iv, next);
    }

    private Value vector(BasicBlock pre, Map<Value, Value> values, Value v) {
        Value wide = values.get(v);
        return wide != null ? wide : broadcast(pre, v);
    }

    private Value broadcast(BasicBlock pre, Value v) {
        return broadcasts.computeIfAbsent(v, scalar -> {
            if (scalar instanceof ConstInt c) return IntVector.splat(c.getI32());
            Value lane = append(pre, new InsertElementInst(ZeroInit.of(VEC), scalar, 0));
            return append(pre, new ShuffleInst(lane, IntVector.splat(0)));
        });
    }

    private static Value bin(BasicBlock bb, Op op, Value l, Value r) {
        return append(bb, new BinaryInst(op, l.getType(), l, r));
    }

    private static Instruction append(BasicBlock bb, Instruction inst) {
        bb.addBeforeTerminator(inst);
        return inst;
    }
}
