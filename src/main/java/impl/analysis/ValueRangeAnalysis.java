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
                    if (proveNonNegative(inst)) {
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

    private boolean proveNonNegative(Instruction inst) {
        if (inst instanceof CastInst cast && cast.getOp() == CastInst.Op.ZEXT) {
            return cast.getSrc().getType() == IntType.I1 || cast.getSrc().getType() == IntType.I8;
        }
        if (inst instanceof BinaryInst bin) {
            Op op = bin.getOp();
            Value l = bin.getLhs();
            Value r = bin.getRhs();
            return switch (op) {
                case ADD -> isBoundedStepAddNonNegative(bin);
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
            return isBoundedPositiveInductionPhi(phi);
        }
        return false;
    }

    private boolean isBoundedStepAddNonNegative(BinaryInst add) {
        if (add.getOp() != Op.ADD || !(add.getRhs() instanceof ConstInt c)) return false;
        int k = c.getI32();
        if (k <= 0 || k > 64) return false;
        if (!(add.getLhs() instanceof PhiInst phi)) return false;
        if (!isNonNegative(phi)) return false;

        BasicBlock phiBlock = phi.getParent();
        if (phiBlock.getTerminator() instanceof CondBrInst cbr && cbr.getCond() instanceof ICmpInst cmp
                && cmp.getLhs() == phi && add.getParent() != cbr.getFalseTarget()) {
            if (isSafeUpperBound(cmp, k)) {
                return true;
            }
        }
        return isBoundedPositiveInductionPhi(phi) && getInductionStep(phi) == k;
    }

    private int getInductionStep(PhiInst phi) {
        if (phi.getNumIncoming() != 2) return -1;
        for (int i = 0; i < 2; i++) {
            Value v = phi.getIncomingValue(i);
            if (v instanceof BinaryInst b && b.getOp() == Op.ADD && b.getLhs() == phi
                    && b.getRhs() instanceof ConstInt c && c.getI32() > 0) {
                return c.getI32();
            }
        }
        return -1;
    }

    private boolean isBoundedPositiveInductionPhi(PhiInst phi) {
        if (phi.getNumIncoming() != 2) return false;
        Value init = null;
        BasicBlock preBlock = null;
        BinaryInst stepAdd = null;
        for (int i = 0; i < 2; i++) {
            Value v = phi.getIncomingValue(i);
            if (v instanceof BinaryInst b && b.getOp() == Op.ADD && b.getLhs() == phi
                    && b.getRhs() instanceof ConstInt c && c.getI32() > 0 && c.getI32() <= 64) {
                stepAdd = b;
            } else {
                init = v;
                preBlock = phi.getIncomingBlock(i);
            }
        }
        if (init == null || stepAdd == null || !isNonNegative(init)) return false;
        int step = ((ConstInt) stepAdd.getRhs()).getI32();

        // 1. 顶检循环：header 判断 phi < bound
        BasicBlock phiBlock = phi.getParent();
        if (phiBlock.getTerminator() instanceof CondBrInst cbr && cbr.getCond() instanceof ICmpInst cmp
                && cmp.getLhs() == phi && stepAdd.getParent() != cbr.getFalseTarget()) {
            if (isSafeUpperBound(cmp, step)) {
                return true;
            }
        }

        // 2. 旋转循环：latch 判断 stepAdd < bound 且 preBlock 入口已校验初值满足同谓词
        BasicBlock latch = stepAdd.getParent();
        if (latch.getTerminator() instanceof CondBrInst cbr && cbr.getTrueTarget() == phiBlock
                && cbr.getCond() instanceof ICmpInst cmp && cmp.getLhs() == stepAdd) {
            if (isSafeUpperBound(cmp, step) && preBlock != null
                    && preBlock.getTerminator() instanceof CondBrInst preCbr
                    && preCbr.getTrueTarget() == phiBlock
                    && preCbr.getCond() instanceof ICmpInst preCmp
                    && preCmp.getPred() == cmp.getPred()
                    && preCmp.getLhs().equals(init)
                    && preCmp.getRhs().equals(cmp.getRhs())) {
                return true;
            }
        }
        return false;
    }

    private static boolean isSafeUpperBound(ICmpInst cmp, int step) {
        if (cmp.getPred() == Pred.SLT && step == 1) {
            return true;
        }
        if (cmp.getPred() == Pred.SLT && cmp.getRhs() instanceof ConstInt bc) {
            return (long) bc.getI32() - 1L + step <= Integer.MAX_VALUE;
        }
        if (cmp.getPred() == Pred.SLE && cmp.getRhs() instanceof ConstInt bc) {
            return (long) bc.getI32() + step <= Integer.MAX_VALUE;
        }
        return false;
    }
}
