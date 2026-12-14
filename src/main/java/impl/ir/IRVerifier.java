package impl.ir;

import impl.analysis.DominatorTree;
import impl.ir.Constant.Param;
import impl.ir.Instruction.AllocaInst;
import impl.ir.Instruction.CondBrInst;
import impl.ir.Instruction.PhiInst;
import impl.ir.Instruction.RetInst;
import impl.ir.Instruction.TerminatorInst;
import impl.ir.Type.IntType;
import impl.ir.Type.PtrType;
import impl.ir.Type.VoidType;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * 内存 SSA IR 结构合法性校验器：在输出前及各 Pass 调试中提前捕获 CFG、Phi 与 SSA 支配违规。
 */
public final class IRVerifier {

    private IRVerifier() {}

    public static void verify(Module module) {
        for (Function fn : module.getFunctions()) {
            if (!fn.isDeclaration()) {
                verifyFunction(fn);
            }
        }
    }

    public static void verifyFunction(Function fn) {
        List<BasicBlock> blocks = fn.getBlocks();
        if (blocks.isEmpty()) {
            throw new IllegalStateException("Function " + fn.getName() + " has no blocks");
        }
        Set<BasicBlock> blockSet = new HashSet<>(blocks);
        Set<Param> paramSet = new HashSet<>(fn.getParams());
        Map<BasicBlock, List<BasicBlock>> preds = fn.computePredecessors();
        DominatorTree dom = new DominatorTree(fn);

        Map<Instruction, Integer> instOrder = new HashMap<>();
        BasicBlock entry = fn.entryBlock();

        for (BasicBlock bb : blocks) {
            if (bb.getParent() != fn) {
                throw new IllegalStateException("Block " + bb.getName() + " wrong parent in " + fn.getName());
            }
            List<Instruction> insts = bb.getInstructions();
            if (insts.isEmpty()) {
                throw new IllegalStateException("Empty block " + bb.getName() + " in " + fn.getName());
            }
            boolean seenNonPhi = false;
            for (int i = 0; i < insts.size(); i++) {
                Instruction inst = insts.get(i);
                if (inst.getParent() != bb) {
                    throw new IllegalStateException("Instruction wrong parent in " + fn.getName() + ":" + bb.getName());
                }
                instOrder.put(inst, i);
                boolean isLast = (i == insts.size() - 1);
                if (inst instanceof PhiInst) {
                    if (seenNonPhi) {
                        throw new IllegalStateException("Phi not at top of block " + bb.getName() + " in " + fn.getName());
                    }
                } else {
                    seenNonPhi = true;
                }
                if (inst.isTerminator() && !isLast) {
                    throw new IllegalStateException("Terminator mid-block in " + bb.getName() + " of " + fn.getName());
                }
                if (isLast && !inst.isTerminator()) {
                    throw new IllegalStateException("Block " + bb.getName() + " lacks terminator in " + fn.getName());
                }
                if (inst instanceof AllocaInst && bb != entry) {
                    throw new IllegalStateException("Alloca outside entry block in " + fn.getName() + ":" + bb.getName());
                }
                if (inst instanceof TerminatorInst term) {
                    for (BasicBlock succ : term.getSuccessors()) {
                        if (!blockSet.contains(succ)) {
                            throw new IllegalStateException("Dangling successor " + succ.getName() + " in " + fn.getName());
                        }
                    }
                }
                if (inst instanceof CondBrInst cbr && cbr.getCond().getType() != IntType.I1) {
                    throw new IllegalStateException("CondBr condition not i1 in " + fn.getName());
                }
                if (inst instanceof RetInst ret) {
                    Value rv = ret.getReturnValue();
                    Type expected = fn.getReturnType();
                    if (expected == VoidType.VOID && rv != null) {
                        throw new IllegalStateException("Void function returns value: " + fn.getName());
                    }
                    if (expected != VoidType.VOID && (rv == null || !rv.getType().equals(expected))) {
                        throw new IllegalStateException("Ret type mismatch in " + fn.getName());
                    }
                }
            }
        }

        // 检查 reachable 块中的 Phi 与 SSA 支配性
        for (BasicBlock bb : blocks) {
            if (!dom.isReachable(bb)) continue;
            List<BasicBlock> bbPreds = preds.get(bb);
            Set<BasicBlock> reachPredSet = new HashSet<>();
            for (BasicBlock p : bbPreds) {
                if (dom.isReachable(p)) {
                    reachPredSet.add(p);
                }
            }
            for (Instruction inst : bb.getInstructions()) {
                if (inst instanceof PhiInst phi) {
                    Set<BasicBlock> phiBlocks = new HashSet<>();
                    for (int i = 0; i < phi.getNumIncoming(); i++) {
                        BasicBlock inBB = phi.getIncomingBlock(i);
                        Value inVal = phi.getIncomingValue(i);
                        if (!phiBlocks.add(inBB)) {
                            throw new IllegalStateException("Duplicate phi incoming block " + inBB.getName() + " in " + fn.getName());
                        }
                        if (!inVal.getType().equals(phi.getType())) {
                            throw new IllegalStateException("Phi incoming type mismatch in " + fn.getName());
                        }
                        if (dom.isReachable(inBB)) {
                            verifyValueUse(inVal, inBB.getTerminator(), inBB, dom, instOrder, paramSet, fn);
                        }
                    }
                    if (!phiBlocks.containsAll(reachPredSet)) {
                        throw new IllegalStateException("Phi missing reachable pred in " + fn.getName() + ":" + bb.getName());
                    }
                    for (BasicBlock pb : phiBlocks) {
                        if (!bbPreds.contains(pb)) {
                            throw new IllegalStateException("Phi has non-pred block " + pb.getName() + " in " + fn.getName() + ":" + bb.getName());
                        }
                    }
                } else {
                    for (Value op : inst.getOperands()) {
                        verifyValueUse(op, inst, bb, dom, instOrder, paramSet, fn);
                    }
                }
            }
        }
    }

    private static void verifyValueUse(Value val, Instruction userInst, BasicBlock userBlock,
                                       DominatorTree dom, Map<Instruction, Integer> instOrder,
                                       Set<Param> paramSet, Function fn) {
        if (val instanceof Param p) {
            if (!paramSet.contains(p)) {
                throw new IllegalStateException("Foreign param used in " + fn.getName());
            }
            return;
        }
        if (val instanceof Instruction defInst) {
            BasicBlock defBlock = defInst.getParent();
            if (defBlock == null || defBlock.getParent() != fn) {
                throw new IllegalStateException("Dangling/foreign instruction operand in " + fn.getName()
                        + " block=" + userBlock.getName() + " op=" + defInst.emitRhs());
            }
            if (defBlock == userBlock) {
                if (instOrder.get(defInst) >= instOrder.get(userInst)) {
                    throw new IllegalStateException("Use before def in same block " + userBlock.getName() + " of " + fn.getName());
                }
            } else if (!dom.dominates(defBlock, userBlock)) {
                throw new IllegalStateException("Non-dominating def from " + defBlock.getName()
                        + " used in " + userBlock.getName() + " of " + fn.getName());
            }
        }
        // Validate ptr basic sanity if needed
        if (val.getType() == VoidType.VOID) {
            throw new IllegalStateException("Void value used as operand in " + fn.getName());
        }
        if (userInst instanceof Instruction.LoadInst load && load.getPtr().getType() != PtrType.PTR) {
            throw new IllegalStateException("Load ptr not PTR in " + fn.getName());
        }
    }
}
