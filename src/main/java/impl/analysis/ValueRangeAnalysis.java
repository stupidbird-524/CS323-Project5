package impl.analysis;

import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.BinaryInst;
import impl.ir.Instruction.BinaryInst.Op;
import impl.ir.Instruction.CastInst;
import impl.ir.Instruction.CondBrInst;
import impl.ir.Instruction.ICmpInst;
import impl.ir.Instruction.ICmpInst.Pred;
import impl.ir.Instruction.PhiInst;
import impl.ir.Instruction.SelectInst;
import impl.ir.Type.IntType;
import impl.ir.Value;
import java.util.HashSet;
import java.util.Set;

/**
 * 保守值域与非负性分析：通过数据流不动点判定函数内可严格证明 >= 0 的 i32 SSA 值。
 * 供算术强度削弱 Pass 将有符号 2 的幂除模与魔数除法省略负数符号位修正。
 */
public final class ValueRangeAnalysis {
    private final Set<Value> nonNegative = new HashSet<>();

    public ValueRangeAnalysis(Function fn) {
        if (fn.isDeclaration()) return;
        boolean changed;
        do {
            changed = false;
            for (BasicBlock bb : fn.getBlocks()) {
                for (Instruction inst : bb.getInstructions()) {
                    if (inst.getType() != IntType.I32 || nonNegative.contains(inst)) continue;
                    if (proveNonNegative(inst, fn)) {
                        nonNegative.add(inst);
                        changed = true;
                    }
                }
            }
        } while (changed);
    }

    public boolean isNonNegative(Value v) {
        if (v instanceof ConstInt ci) {
            return ci.getIntType() == IntType.I32 && ci.getI32() >= 0;
        }
        return nonNegative.contains(v);
    }

    private boolean proveNonNegative(Instruction inst, Function fn) {
        if (inst instanceof CastInst cast && cast.getOp() == CastInst.Op.ZEXT) {
            return cast.getSrc().getType() == IntType.I1 || cast.getSrc().getType() == IntType.I8;
        }
        if (inst instanceof BinaryInst bin) {
            Op op = bin.getOp();
            Value l = bin.getLhs();
            Value r = bin.getRhs();
            return switch (op) {
                case AND -> isNonNegative(l) || isNonNegative(r);
                case OR, XOR -> isNonNegative(l) && isNonNegative(r);
                case LSHR -> isNonNegative(l) || (r instanceof ConstInt c && (c.getI32() & 31) >= 1);
                case ASHR -> isNonNegative(l);
                case SDIV -> isNonNegative(l) && r instanceof ConstInt c && c.getI32() > 0;
                case SREM -> isNonNegative(l);
                default -> false;
            };
        }
        if (inst instanceof SelectInst sel) {
            return isNonNegative(sel.getTrueVal()) && isNonNegative(sel.getFalseVal());
        }
        if (inst instanceof PhiInst phi) {
            // 情况 1：所有前驱输入皆非负
            boolean allNonNeg = phi.getNumIncoming() > 0;
            for (int i = 0; i < phi.getNumIncoming(); i++) {
                Value v = phi.getIncomingValue(i);
                if (v == phi) continue;
                if (!isNonNegative(v)) {
                    allNonNeg = false;
                    break;
                }
            }
            if (allNonNeg) return true;

            // 情况 2：经典单步递增计数循环归纳变量 phi = [init >= 0, pre], [phi + 1, latch] 且受 phi < bound 保护
            return isBoundedPositiveInductionPhi(phi, fn);
        }
        return false;
    }

    private boolean isBoundedPositiveInductionPhi(PhiInst phi, Function fn) {
        if (phi.getNumIncoming() != 2) return false;
        Value init = null;
        BinaryInst stepAdd = null;
        for (int i = 0; i < 2; i++) {
            Value v = phi.getIncomingValue(i);
            if (v instanceof BinaryInst b && b.getOp() == Op.ADD && b.getLhs() == phi
                    && b.getRhs() instanceof ConstInt c && c.getI32() == 1) {
                stepAdd = b;
            } else {
                init = v;
            }
        }
        if (init == null || stepAdd == null || !isNonNegative(init)) return false;

        // 确认 stepAdd 只在某个受 phi < bound 支配/守卫的条件跳转真分支后执行（无 32 位上溢到负数）
        BasicBlock phiBlock = phi.getParent();
        if (phiBlock.getTerminator() instanceof CondBrInst cbr && cbr.getCond() instanceof ICmpInst cmp) {
            if (cmp.getLhs() == phi && (cmp.getPred() == Pred.SLT
                    || (cmp.getPred() == Pred.SLE && cmp.getRhs() instanceof ConstInt bc && bc.getI32() < Integer.MAX_VALUE))) {
                // 确认 stepAdd 所在块可达自 trueTarget，且 falseTarget 退出循环
                BasicBlock t = cbr.getTrueTarget();
                if (t == stepAdd.getParent() || (phiBlock != stepAdd.getParent() && stepAdd.getParent() != cbr.getFalseTarget())) {
                    return true;
                }
            }
        }
        // 也支持循环旋转后的 latch 检查: latch 块条件是 stepAdd < bound 且回边跳回 phiBlock
        BasicBlock latch = stepAdd.getParent();
        if (latch.getTerminator() instanceof CondBrInst cbr && cbr.getTrueTarget() == phiBlock
                && cbr.getCond() instanceof ICmpInst cmp && cmp.getLhs() == stepAdd) {
            if (cmp.getPred() == Pred.SLT
                    || (cmp.getPred() == Pred.SLE && cmp.getRhs() instanceof ConstInt bc && bc.getI32() < Integer.MAX_VALUE)) {
                return true;
            }
        }
        return false;
    }
}
