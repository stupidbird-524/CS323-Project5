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
import impl.ir.Instruction.ICmpInst.Pred;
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
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * 单块、步长 +1 的 i32 循环向量化。与 LoopUnroll 共用 i64 行程计算、标量尾部和出口 Phi。
 * 支持 a[i]、a[i +/- 循环不变量]，主循环入口检查偏移下标连续，读写之间检查跨轮依赖。
 * 先完整验证依赖再生成 IR；不满足条件时由展开器继续处理原标量循环。
 */
final class LoopVectorizer {
    private static final VectorType VEC = VectorType.I32X4;
    private static final int WIDTH = 4;
    private final PhiInst iv;
    private final List<Instruction> body;
    private final List<Reduction> reductions;
    private final Set<BinaryInst> shiftedIndices;
    private final boolean needsIndices;
    private final Map<Value, Value> broadcasts = new HashMap<>();

    private LoopVectorizer(PhiInst iv, List<Instruction> body, List<Reduction> reductions,
                           Set<BinaryInst> shiftedIndices, boolean needsIndices) {
        this.iv = iv;
        this.body = body;
        this.reductions = reductions;
        this.shiftedIndices = shiftedIndices;
        this.needsIndices = needsIndices;
    }

    private enum Kind { SUM, DIFFERENCE, MIN, MAX }

    private record Reduction(PhiInst phi, Value term, Kind kind) {
        boolean extremum() {
            return kind == Kind.MIN || kind == Kind.MAX;
        }

        Value combine(BasicBlock bb, Value x, Value y) {
            if (!extremum()) return bin(bb, Op.ADD, x, y);
            Value cmp = append(bb, new ICmpInst(kind == Kind.MIN ? Pred.SLT : Pred.SGT, x, y));
            return append(bb, new SelectInst(cmp, x, y));
        }
    }

    private static Reduction extremum(BasicBlock bb, PhiInst phi, Map<Value, Set<Instruction>> uses) {
        if (phi.getType() != IntType.I32 || !(phi.getIncomingValueForBlock(bb) instanceof SelectInst sel)
                || sel.getParent() != bb || !(sel.getCond() instanceof ICmpInst test) || test.getParent() != bb
                || uses.get(test).size() != 1 || uses.get(phi).size() != 2
                || uses.get(sel).stream().anyMatch(u -> u != phi && u.getParent() == bb)) return null;
        Value x = sel.getTrueVal(), y = sel.getFalseVal();
        if (x == y || (x != phi && y != phi)) return null;
        // 把条件统一到 select(x < y, x, y) 形式；相等时选哪一臂都一样。
        Pred pred = test.getPred();
        if (test.getLhs() == y && test.getRhs() == x) pred = pred.swap();
        else if (test.getLhs() != x || test.getRhs() != y) return null;
        Value term = x == phi ? y : x;
        return switch (pred) {
            case SLT, SLE -> new Reduction(phi, term, Kind.MIN);
            case SGT, SGE -> new Reduction(phi, term, Kind.MAX);
            default -> null;
        };
    }

    static LoopVectorizer analyze(BasicBlock bb, List<Instruction> insts, PhiInst iv, BinaryInst step,
                                  ICmpInst cmp, Map<PhiInst, ReductionPhi> scalarReductions,
                                  Map<Value, Set<Instruction>> uses) {
        if (bb.getPhis().size() > 3) return null;
        List<Reduction> reductions = new ArrayList<>();
        Set<Instruction> updates = new LinkedHashSet<>();
        for (PhiInst phi : bb.getPhis()) {
            if (phi == iv) continue;
            ReductionPhi r = scalarReductions.get(phi);
            if (r == null) {
                Reduction ext = extremum(bb, phi, uses);
                if (ext == null) return null;
                reductions.add(ext);
                SelectInst sel = (SelectInst) phi.getIncomingValueForBlock(bb);
                updates.add(sel);
                updates.add((ICmpInst) sel.getCond());
            } else {
                if (r.scale() != null || (r.op() != Op.ADD && r.op() != Op.SUB)) return null;
                reductions.add(new Reduction(phi, r.termExpr(), r.op() == Op.ADD ? Kind.SUM : Kind.DIFFERENCE));
                updates.add(r.updateBin());
            }
        }

        Set<BinaryInst> shiftedIndices = new LinkedHashSet<>();
        for (Instruction inst : insts) {
            if (!(inst instanceof GetElementPtrInst g)) continue;
            if (!contiguousBase(g, iv)) return null;
            Value idx = g.getIndex(1);
            if (idx == iv) continue;
            if (!(idx instanceof BinaryInst offset) || !unitStride(offset, iv)) return null;
            shiftedIndices.add(offset);
        }

        List<Instruction> body = new ArrayList<>();
        List<Value> accesses = new ArrayList<>();
        List<Value> writes = new ArrayList<>();
        boolean needsIndices = false;
        for (Instruction inst : insts) {
            if (inst == cmp) continue;
            // 地址按组计算一次；若 i+1 还参与算术，则额外生成每个 lane 的值。
            if ((inst == step || shiftedIndices.contains(inst)) && uses.getOrDefault(inst, Set.of()).stream()
                    .allMatch(u -> u == iv || u == cmp || u instanceof GetElementPtrInst
                            || (inst == step && u.getParent() != bb))) continue;
            if (!(inst instanceof GetElementPtrInst) && inst.getOperands().contains(iv)) needsIndices = true;
            if (updates.contains(inst)) continue;
            // 除步进值和归约值外，不能有标量结果需要从最后一轮带到循环外。
            if (inst != step && uses.getOrDefault(inst, Set.of()).stream().anyMatch(u -> u.getParent() != bb)) return null;
            if (inst instanceof GetElementPtrInst g) {
                // 已在上方完整检查连续性与下标约束
            } else if (inst instanceof LoadInst l) {
                if (l.getType() != IntType.I32 || !localAddress(l.getPtr(), bb)) return null;
                accesses.add(l.getPtr());
            } else if (inst instanceof StoreInst s) {
                if (s.getVal().getType() != IntType.I32 || !localAddress(s.getPtr(), bb)) return null;
                writes.add(s.getPtr());
            } else if (inst instanceof BinaryInst b) {
                if (b.getType() != IntType.I32) return null;
                // 常数除模可逐 lane 执行。0 和 -1 分别有除零、INT_MIN / -1 风险。
                if (b.getOp().mayTrap() && (!(b.getRhs() instanceof ConstInt d)
                        || d.isZero() || d.getI32() == -1)) return null;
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
        if (writes.isEmpty() && reductions.isEmpty()) return null;
        if (!writes.isEmpty()) {
            AliasAnalysis aa = new AliasAnalysis(bb.getParent());
            // 同一条 GEP 是原地更新。不同 GEP 必须证明跨轮互斥，包括两次写之间。
            for (Value write : writes) {
                for (Value ptr : accesses) {
                    if (ptr != write && aa.alias(AliasAnalysis.underlyingObject(ptr),
                            AliasAnalysis.underlyingObject(write)) != AliasResult.NO_ALIAS) return null;
                }
                accesses.add(write);
            }
        }
        return new LoopVectorizer(iv, body, reductions, shiftedIndices, needsIndices);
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

    private static boolean unitStride(BinaryInst b, PhiInst iv) {
        if (b.getParent() != iv.getParent() || b.getType() != IntType.I32) return false;
        Value offset;
        if (b.getLhs() == iv && (b.getOp() == Op.ADD || b.getOp() == Op.SUB)) offset = b.getRhs();
        else if (b.getRhs() == iv && b.getOp() == Op.ADD) offset = b.getLhs();
        else return false;
        return !(offset instanceof Instruction def && def.getParent() == iv.getParent());
    }

    Value guardIndices(BasicBlock pre, Value enter, Value start, Value end) {
        // 主循环最多执行 2^32-1 项。对步长 +1 的 i32 序列，首项 <= 末项等价于中间不回绕。
        Value last = null;
        for (BinaryInst idx : shiftedIndices) {
            if (idx.getRhs() instanceof ConstInt c && idx.getOp() == Op.ADD) {
                int k = c.getI32();
                if (k == 1 || (k < 0 && start instanceof ConstInt s
                        && (long) s.getI32() + k >= Integer.MIN_VALUE)) continue;
            }
            if (last == null) last = bin(pre, Op.ADD, end, ConstInt.i32(-1));
            Value firstIndex = append(pre, idx.cloneWithRemap(Map.of(iv, start), null));
            Value lastIndex = append(pre, idx.cloneWithRemap(Map.of(iv, last), null));
            Value ordered = append(pre, new ICmpInst(Pred.SLE, firstIndex, lastIndex));
            enter = bin(pre, Op.AND, enter, ordered);
        }
        return enter;
    }

    int factor() {
        // 每次回边处理 2 或 4 组，摊薄 -O0 后端的跨块栈读写。
        return body.size() <= 10 ? WIDTH * 4 : WIDTH * 2;
    }

    void emit(BasicBlock oldPre, BasicBlock pre, BasicBlock main, BasicBlock exit,
              Map<PhiInst, Value> results, Map<Value, Value> lastIteration) {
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
        for (BinaryInst idx : shiftedIndices) {
            gepRemap.put(idx, append(main, idx.cloneWithRemap(gepRemap, null)));
        }

        Map<Reduction, List<Value>> terms = new HashMap<>();
        for (Reduction r : reductions) terms.put(r, new ArrayList<>());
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
            for (Reduction r : reductions) terms.get(r).add(vector(pre, values, r.term()));
        }

        for (Reduction r : reductions) {
            PhiInst acc = new PhiInst(VEC);
            main.addFirst(acc);
            Value init = r.phi().getIncomingValueForBlock(oldPre);
            // min/max 重复合并初值不改变结果；加减法的初值只能在退出时计入一次。
            acc.addIncoming(pre, r.extremum() ? broadcast(pre, init) : ZeroInit.of(VEC));
            List<Value> parts = terms.get(r);
            Value total = r.combine(main, parts.get(0), parts.get(1));
            if (parts.size() == 4) {
                total = r.combine(main, total, r.combine(main, parts.get(2), parts.get(3)));
            }
            Value next = r.combine(main, acc, total);
            acc.addIncoming(main, next);
            Value high = append(exit, new ShuffleInst(next, new IntVector(2, 3, 0, 1)));
            Value pairs = r.combine(exit, next, high);
            Value lo = append(exit, new ExtractElementInst(pairs, 0));
            Value hi = append(exit, new ExtractElementInst(pairs, 1));
            Value result = r.combine(exit, lo, hi);
            if (!r.extremum()) result = bin(exit, r.kind() == Kind.SUM ? Op.ADD : Op.SUB, init, result);
            results.put(r.phi(), result);
            lastIteration.put(r.phi().getIncomingValueForBlock(iv.getParent()), result);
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
