package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Constant.UndefValue;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.BinaryInst;
import impl.ir.Instruction.BrInst;
import impl.ir.Instruction.CallInst;
import impl.ir.Instruction.CastInst;
import impl.ir.Instruction.CondBrInst;
import impl.ir.Instruction.ICmpInst;
import impl.ir.Instruction.PhiInst;
import impl.ir.Instruction.SelectInst;
import impl.ir.Module;
import impl.ir.Type.IntType;
import impl.ir.Type.VectorType;
import impl.ir.Value;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Queue;
import java.util.Set;

/**
 * 稀疏条件常量传播 Pass（Sparse Conditional Constant Propagation, SCCP）。
 *
 * 1. 优化动机：沿控制流与 SSA 数据流同步传播常量并剪除不可达分支，补齐比较指令、select、
 *    控制流合并常量以及纯 @__spl_pow(const, const) 的编译期折叠。
 * 2. 核心算法：Wegman–Zadeck 格理论（TOP / CONST / OVERDEFINED）双工作表不动点迭代：
 *    CFG 边工作表仅标记可达边，SSA 值工作表沿 Def-Use 传播格值收敛。
 * 3. 正确性边界：sdiv / srem 常量折叠严格排除除数为 0 与 INT_MIN / -1 边界组合；
 *    __spl_pow 折叠与 runtime.c 保持完全一致（负指数返回 0、0^0 返回 1、32 位无符号乘法回绕）。
 * 4. 示例：2^3^2 在编译期直接折叠为 512；if (0) { ... } else { ... } 直接剪除死分支。
 */
public final class SCCPPass implements IRPass {

    public enum Kind { TOP, CONST, OVERDEFINED }

    public record Lattice(Kind kind, ConstInt constant) {
        static final Lattice TOP = new Lattice(Kind.TOP, null);
        static final Lattice OVERDEFINED = new Lattice(Kind.OVERDEFINED, null);

        static Lattice of(ConstInt c) {
            return new Lattice(Kind.CONST, c);
        }

        Lattice meet(Lattice other) {
            if (this.kind == Kind.TOP) return other;
            if (other.kind == Kind.TOP) return this;
            if (this.kind == Kind.OVERDEFINED || other.kind == Kind.OVERDEFINED) return OVERDEFINED;
            if (this.constant.equals(other.constant)) return this;
            return OVERDEFINED;
        }
    }

    private record Edge(BasicBlock from, BasicBlock to) {}

    @Override
    public String name() {
        return "SCCP";
    }

    @Override
    public boolean run(Module module) {
        boolean anyChanged = false;
        CFGSimplifyPass cfg = new CFGSimplifyPass();
        for (Function fn : module.getFunctions()) {
            if (!fn.isDeclaration()) {
                anyChanged |= runOnFunction(fn, cfg);
            }
        }
        return anyChanged;
    }

    private boolean runOnFunction(Function fn, CFGSimplifyPass cfg) {
        BasicBlock entry = fn.entryBlock();
        if (entry == null) return false;

        Map<Value, Set<Instruction>> useMap = fn.buildUseMap();
        Map<Value, Lattice> values = new HashMap<>();
        Set<BasicBlock> execBlocks = new HashSet<>();
        Set<Edge> execEdges = new HashSet<>();
        Queue<Edge> cfgWorklist = new ArrayDeque<>();
        Queue<Instruction> ssaWorklist = new ArrayDeque<>();

        cfgWorklist.add(new Edge(null, entry));

        while (!cfgWorklist.isEmpty() || !ssaWorklist.isEmpty()) {
            while (!cfgWorklist.isEmpty()) {
                Edge e = cfgWorklist.poll();
                if (!execEdges.add(e)) continue;

                BasicBlock bb = e.to();
                boolean firstVisit = execBlocks.add(bb);

                // Phi 总是需要按新到达的边更新
                for (PhiInst phi : bb.getPhis()) {
                    visitPhi(phi, e.from(), values, ssaWorklist, useMap);
                }

                if (firstVisit) {
                    for (Instruction inst : bb.getInstructions()) {
                        if (!(inst instanceof PhiInst)) {
                            visitInstruction(inst, execBlocks, values, cfgWorklist, ssaWorklist, useMap);
                        }
                    }
                }
            }

            while (!ssaWorklist.isEmpty()) {
                Instruction inst = ssaWorklist.poll();
                BasicBlock bb = inst.getParent();
                if (bb == null || !execBlocks.contains(bb)) continue;
                if (inst instanceof PhiInst phi) {
                    recomputePhi(phi, execEdges, values, ssaWorklist, useMap);
                } else {
                    visitInstruction(inst, execBlocks, values, cfgWorklist, ssaWorklist, useMap);
                }
            }
        }

        boolean changed = false;

        // 1. 替换所有已证明为常量的 SSA 指令，并折叠常量条件分支
        for (BasicBlock bb : new ArrayList<>(fn.getBlocks())) {
            if (!execBlocks.contains(bb)) continue;
            for (Instruction inst : new ArrayList<>(bb.getInstructions())) {
                if (inst instanceof CondBrInst cbr) {
                    Lattice cl = getLattice(cbr.getCond(), values);
                    if (cl.kind() == Kind.CONST) {
                        BasicBlock kept = cl.constant().isZero() ? cbr.getFalseTarget() : cbr.getTrueTarget();
                        BasicBlock dropped = cl.constant().isZero() ? cbr.getTrueTarget() : cbr.getFalseTarget();
                        bb.removeInst(cbr);
                        bb.addInst(new BrInst(kept));
                        if (dropped != kept) {
                            for (PhiInst phi : dropped.getPhis()) {
                                phi.removeIncoming(bb);
                            }
                        }
                        changed = true;
                    }
                } else if (!inst.isTerminator() && !inst.hasSideEffects()) {
                    Lattice lv = getLattice(inst, values);
                    if (lv.kind() == Kind.CONST) {
                        fn.replaceAllUsesWith(inst, lv.constant(), useMap);
                        inst.removeFromParent();
                        changed = true;
                    }
                }
            }
        }

        // 2. 删除不可达块与单边 Phi
        changed |= cfg.runOnFunction(fn);
        return changed;
    }

    private Lattice getLattice(Value v, Map<Value, Lattice> values) {
        if (v instanceof ConstInt ci) {
            return Lattice.of(ci);
        }
        if (v instanceof UndefValue) {
            return Lattice.TOP;
        }
        if (!(v instanceof Instruction)) {
            return Lattice.OVERDEFINED;
        }
        return values.getOrDefault(v, Lattice.TOP);
    }

    private void updateLattice(Instruction inst, Lattice newLat, Map<Value, Lattice> values,
                               Queue<Instruction> ssaWorklist, Map<Value, Set<Instruction>> useMap) {
        Lattice oldLat = values.getOrDefault(inst, Lattice.TOP);
        if (!oldLat.equals(newLat)) {
            values.put(inst, newLat);
            for (Instruction u : useMap.getOrDefault(inst, Set.of())) {
                ssaWorklist.add(u);
            }
        }
    }

    private void visitPhi(PhiInst phi, BasicBlock incomingPred, Map<Value, Lattice> values,
                          Queue<Instruction> ssaWorklist, Map<Value, Set<Instruction>> useMap) {
        if (incomingPred == null) return;
        Value v = phi.getIncomingValueForBlock(incomingPred);
        if (v == null) return;
        Lattice oldLat = values.getOrDefault(phi, Lattice.TOP);
        Lattice newLat = oldLat.meet(getLattice(v, values));
        if (!oldLat.equals(newLat)) {
            values.put(phi, newLat);
            for (Instruction u : useMap.getOrDefault(phi, Set.of())) {
                ssaWorklist.add(u);
            }
        }
    }

    private void recomputePhi(PhiInst phi, Set<Edge> execEdges, Map<Value, Lattice> values,
                              Queue<Instruction> ssaWorklist, Map<Value, Set<Instruction>> useMap) {
        BasicBlock bb = phi.getParent();
        Lattice acc = Lattice.TOP;
        for (int i = 0; i < phi.getNumIncoming(); i++) {
            BasicBlock pred = phi.getIncomingBlock(i);
            if (execEdges.contains(new Edge(pred, bb))) {
                acc = acc.meet(getLattice(phi.getIncomingValue(i), values));
                if (acc.kind() == Kind.OVERDEFINED) break;
            }
        }
        updateLattice(phi, acc, values, ssaWorklist, useMap);
    }

    private void visitInstruction(Instruction inst, Set<BasicBlock> execBlocks,
                                  Map<Value, Lattice> values, Queue<Edge> cfgWorklist,
                                  Queue<Instruction> ssaWorklist, Map<Value, Set<Instruction>> useMap) {
        BasicBlock bb = inst.getParent();
        if (inst instanceof BrInst br) {
            cfgWorklist.add(new Edge(bb, br.getTarget()));
            return;
        }
        if (inst instanceof CondBrInst cbr) {
            Lattice cl = getLattice(cbr.getCond(), values);
            if (cl.kind() == Kind.TOP) return;
            if (cl.kind() == Kind.CONST) {
                BasicBlock target = cl.constant().isZero() ? cbr.getFalseTarget() : cbr.getTrueTarget();
                cfgWorklist.add(new Edge(bb, target));
            } else {
                cfgWorklist.add(new Edge(bb, cbr.getTrueTarget()));
                cfgWorklist.add(new Edge(bb, cbr.getFalseTarget()));
            }
            return;
        }
        if (inst.isTerminator()) return;

        Lattice res = evalInstruction(inst, values);
        updateLattice(inst, res, values, ssaWorklist, useMap);
    }

    private Lattice evalInstruction(Instruction inst, Map<Value, Lattice> values) {
        if (inst.getType() instanceof VectorType) return Lattice.OVERDEFINED;
        if (inst instanceof BinaryInst bin) {
            Lattice l = getLattice(bin.getLhs(), values);
            Lattice r = getLattice(bin.getRhs(), values);
            if (bin.getOp() == BinaryInst.Op.MUL) {
                if ((l.kind() == Kind.CONST && l.constant().isZero())
                        || (r.kind() == Kind.CONST && r.constant().isZero())) {
                    return Lattice.of(ConstInt.of((IntType) bin.getType(), 0));
                }
            }
            if (bin.getOp() == BinaryInst.Op.AND) {
                if ((l.kind() == Kind.CONST && l.constant().isZero())
                        || (r.kind() == Kind.CONST && r.constant().isZero())) {
                    return Lattice.of(ConstInt.of((IntType) bin.getType(), 0));
                }
            }
            if (bin.getOp() == BinaryInst.Op.OR) {
                if ((l.kind() == Kind.CONST && l.constant().getValue() == -1L)
                        || (r.kind() == Kind.CONST && r.constant().getValue() == -1L)) {
                    return Lattice.of(ConstInt.of((IntType) bin.getType(), -1L));
                }
            }
            if (l.kind() == Kind.TOP || r.kind() == Kind.TOP) return Lattice.TOP;
            if (l.kind() == Kind.OVERDEFINED || r.kind() == Kind.OVERDEFINED) return Lattice.OVERDEFINED;
            return evalBinary((IntType) bin.getType(), bin.getOp(), l.constant(), r.constant());
        }
        if (inst instanceof ICmpInst icmp) {
            Lattice l = getLattice(icmp.getLhs(), values);
            Lattice r = getLattice(icmp.getRhs(), values);
            if (l.kind() == Kind.TOP || r.kind() == Kind.TOP) return Lattice.TOP;
            if (l.kind() == Kind.OVERDEFINED || r.kind() == Kind.OVERDEFINED) return Lattice.OVERDEFINED;
            return Lattice.of(ConstInt.i1(evalICmp(icmp.getPred(), l.constant(), r.constant())));
        }
        if (inst instanceof CastInst cast) {
            Lattice s = getLattice(cast.getSrc(), values);
            if (s.kind() != Kind.CONST) return s;
            return Lattice.of(evalCast(cast.getOp(), (IntType) cast.getType(), s.constant()));
        }
        if (inst instanceof SelectInst sel) {
            Lattice c = getLattice(sel.getCond(), values);
            if (c.kind() == Kind.TOP) return Lattice.TOP;
            if (c.kind() == Kind.CONST) {
                return getLattice(c.constant().isZero() ? sel.getFalseVal() : sel.getTrueVal(), values);
            }
            return getLattice(sel.getTrueVal(), values).meet(getLattice(sel.getFalseVal(), values));
        }
        if (inst instanceof CallInst call && "__spl_pow".equals(call.getCallee().getName())) {
            Lattice la = getLattice(call.getArg(0), values);
            Lattice lb = getLattice(call.getArg(1), values);
            if (la.kind() == Kind.TOP || lb.kind() == Kind.TOP) return Lattice.TOP;
            if (la.kind() == Kind.CONST && lb.kind() == Kind.CONST) {
                return Lattice.of(ConstInt.i32(evalSplPow(la.constant().getI32(), lb.constant().getI32())));
            }
            return Lattice.OVERDEFINED;
        }
        return Lattice.OVERDEFINED;
    }

    public static ConstInt evalBinaryConst(IntType type, BinaryInst.Op op, ConstInt lc, ConstInt rc) {
        Lattice lat = evalBinary(type, op, lc, rc);
        return lat.kind() == Kind.CONST ? lat.constant() : null;
    }

    public static Lattice evalBinary(IntType type, BinaryInst.Op op, ConstInt lc, ConstInt rc) {
        if (type == IntType.I32) {
            int a = lc.getI32();
            int b = rc.getI32();
            return switch (op) {
                case ADD -> Lattice.of(ConstInt.i32(a + b));
                case SUB -> Lattice.of(ConstInt.i32(a - b));
                case MUL -> Lattice.of(ConstInt.i32(a * b));
                case SDIV -> (b == 0 || (a == Integer.MIN_VALUE && b == -1))
                        ? Lattice.OVERDEFINED : Lattice.of(ConstInt.i32(a / b));
                case SREM -> (b == 0 || (a == Integer.MIN_VALUE && b == -1))
                        ? Lattice.OVERDEFINED : Lattice.of(ConstInt.i32(a % b));
                case SHL -> Lattice.of(ConstInt.i32(a << (b & 31)));
                case ASHR -> Lattice.of(ConstInt.i32(a >> (b & 31)));
                case LSHR -> Lattice.of(ConstInt.i32(a >>> (b & 31)));
                case AND -> Lattice.of(ConstInt.i32(a & b));
                case OR -> Lattice.of(ConstInt.i32(a | b));
                case XOR -> Lattice.of(ConstInt.i32(a ^ b));
            };
        }
        long a = lc.getValue();
        long b = rc.getValue();
        return switch (op) {
            case ADD -> Lattice.of(ConstInt.of(type, a + b));
            case SUB -> Lattice.of(ConstInt.of(type, a - b));
            case MUL -> Lattice.of(ConstInt.of(type, a * b));
            case SDIV -> (b == 0 || (a == Long.MIN_VALUE && b == -1))
                    ? Lattice.OVERDEFINED : Lattice.of(ConstInt.of(type, a / b));
            case SREM -> (b == 0 || (a == Long.MIN_VALUE && b == -1))
                    ? Lattice.OVERDEFINED : Lattice.of(ConstInt.of(type, a % b));
            case SHL -> Lattice.of(ConstInt.of(type, a << b));
            case ASHR -> Lattice.of(ConstInt.of(type, a >> b));
            case LSHR -> Lattice.of(ConstInt.of(type, a >>> b));
            case AND -> Lattice.of(ConstInt.of(type, a & b));
            case OR -> Lattice.of(ConstInt.of(type, a | b));
            case XOR -> Lattice.of(ConstInt.of(type, a ^ b));
        };
    }

    public static boolean evalICmp(ICmpInst.Pred pred, ConstInt lc, ConstInt rc) {
        if (lc.getIntType() == IntType.I1) {
            int a = (int) lc.getValue();
            int b = (int) rc.getValue();
            return switch (pred) {
                case EQ -> a == b;
                case NE -> a != b;
                case ULT -> Integer.compareUnsigned(a, b) < 0;
                case ULE -> Integer.compareUnsigned(a, b) <= 0;
                case UGT -> Integer.compareUnsigned(a, b) > 0;
                case UGE -> Integer.compareUnsigned(a, b) >= 0;
                case SLT -> a > b; // i1 有符号语义: 1 为 -1, 0 为 0
                case SLE -> a >= b;
                case SGT -> a < b;
                case SGE -> a <= b;
            };
        }
        long a = lc.getValue();
        long b = rc.getValue();
        return switch (pred) {
            case EQ -> a == b;
            case NE -> a != b;
            case SLT -> a < b;
            case SLE -> a <= b;
            case SGT -> a > b;
            case SGE -> a >= b;
            case ULT -> Long.compareUnsigned(a, b) < 0;
            case ULE -> Long.compareUnsigned(a, b) <= 0;
            case UGT -> Long.compareUnsigned(a, b) > 0;
            case UGE -> Long.compareUnsigned(a, b) >= 0;
        };
    }

    public static ConstInt evalCast(CastInst.Op op, IntType target, ConstInt src) {
        long val = src.getValue();
        if (op == CastInst.Op.ZEXT) {
            long unsigned = switch (src.getIntType()) {
                case I1 -> val & 1L;
                case I8 -> val & 0xFFL;
                case I32 -> val & 0xFFFFFFFFL;
                case I64 -> val;
            };
            return ConstInt.of(target, unsigned);
        }
        if (op == CastInst.Op.SEXT) {
            long signed = (src.getIntType() == IntType.I1) ? (val != 0 ? -1L : 0L) : val;
            return ConstInt.of(target, signed);
        }
        return ConstInt.of(target, val);
    }

    /** 与 runtime/runtime.c 中 __spl_pow 完全一致的 32 位整数快速幂常量求值。 */
    public static int evalSplPow(int a, int b) {
        if (b < 0) return 0;
        int result = 1;
        while (b != 0) {
            if ((b & 1) != 0) {
                result *= a;
            }
            a *= a;
            b >>>= 1;
        }
        return result;
    }
}
