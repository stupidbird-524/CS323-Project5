package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.BrInst;
import impl.ir.Instruction.CondBrInst;
import impl.ir.Instruction.PhiInst;
import impl.ir.Instruction.TerminatorInst;
import impl.ir.Module;
import impl.ir.Value;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Queue;
import java.util.Set;

/**
 * CFG 化简 Pass（Control Flow Graph Simplification）。
 *
 * 1. 优化动机：消除多余跳转块、不可达基本块、常量条件跳转以及单前驱线性块边界，
 *    减少运行期分支指令，并在 clang -O0 下减少 RegAllocFast 的跨块栈溢出。
 * 2. 核心算法：不动点迭代执行（1）常量/同目标 CondBr 规范化；（2）BFS 清理不可达块；
 *    （3）单入口/同值 Phi 消除；（4）单前驱线性块合并；（5）空跳转蹦床块穿线消除。
 * 3. 正确性边界：蹦床块穿线时仅在目标块无 Phi、或所有前驱不会与目标块已有前驱冲突时才合并，
 *    保证 Phi 前驱集合与 CFG 严格一致且无重复标签。
 * 4. 示例：if.then { br if.end } + if.else { br if.end } -> cond_br 直接收缩为 br if.end。
 */
public final class CFGSimplifyPass implements IRPass {

    @Override
    public String name() {
        return "CFGSimplify";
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

    public boolean runOnFunction(Function fn) {
        boolean anyChanged = false;
        boolean changed;
        do {
            changed = false;
            changed |= normalizeBranches(fn);
            changed |= removeUnreachableBlocks(fn);
            changed |= simplifyPhis(fn);
            changed |= mergeLinearBlocks(fn);
            changed |= eliminateEmptyTrampolines(fn);
            anyChanged |= changed;
        } while (changed);
        return anyChanged;
    }

    private boolean normalizeBranches(Function fn) {
        boolean changed = false;
        for (BasicBlock bb : fn.getBlocks()) {
            TerminatorInst term = bb.getTerminator();
            if (!(term instanceof CondBrInst cbr)) continue;

            BasicBlock tt = cbr.getTrueTarget();
            BasicBlock ft = cbr.getFalseTarget();
            if (tt == ft) {
                bb.removeInst(cbr);
                bb.addInst(new BrInst(tt));
                changed = true;
            } else if (cbr.getCond() instanceof ConstInt ci) {
                BasicBlock kept = ci.isZero() ? ft : tt;
                BasicBlock dropped = ci.isZero() ? tt : ft;
                bb.removeInst(cbr);
                bb.addInst(new BrInst(kept));
                for (PhiInst phi : dropped.getPhis()) {
                    phi.removeIncoming(bb);
                }
                changed = true;
            }
        }
        return changed;
    }

    private boolean removeUnreachableBlocks(Function fn) {
        BasicBlock entry = fn.entryBlock();
        if (entry == null) return false;
        Set<BasicBlock> visited = new HashSet<>();
        Queue<BasicBlock> q = new ArrayDeque<>();
        visited.add(entry);
        q.add(entry);
        while (!q.isEmpty()) {
            BasicBlock cur = q.poll();
            for (BasicBlock succ : cur.getSuccessors()) {
                if (visited.add(succ)) {
                    q.add(succ);
                }
            }
        }
        boolean changed = false;
        List<BasicBlock> all = new ArrayList<>(fn.getBlocks());
        for (BasicBlock bb : all) {
            if (!visited.contains(bb)) {
                fn.removeBlock(bb);
                changed = true;
            }
        }
        return changed;
    }

    private boolean simplifyPhis(Function fn) {
        boolean changed = false;
        boolean localChanged;
        do {
            localChanged = false;
            for (BasicBlock bb : fn.getBlocks()) {
                List<PhiInst> phis = bb.getPhis();
                for (PhiInst phi : phis) {
                    if (phi.getNumIncoming() == 0) continue;
                    Value unique = null;
                    boolean same = true;
                    for (int i = 0; i < phi.getNumIncoming(); i++) {
                        Value v = phi.getIncomingValue(i);
                        if (v == phi) continue;
                        if (unique == null) {
                            unique = v;
                        } else if (!unique.equals(v)) {
                            same = false;
                            break;
                        }
                    }
                    if (same) {
                        Value replacement = unique != null ? unique : ConstInt.i32(0);
                        fn.replaceAllUsesWith(phi, replacement);
                        bb.removeInst(phi);
                        localChanged = true;
                        changed = true;
                    }
                }
            }
        } while (localChanged);
        return changed;
    }

    private boolean mergeLinearBlocks(Function fn) {
        Map<BasicBlock, List<BasicBlock>> preds = fn.computePredecessors();
        BasicBlock entry = fn.entryBlock();
        for (BasicBlock bb : new ArrayList<>(fn.getBlocks())) {
            if (bb.getParent() == null) continue;
            TerminatorInst term = bb.getTerminator();
            if (!(term instanceof BrInst br)) continue;
            BasicBlock succ = br.getTarget();
            if (succ == bb || succ == entry) continue;
            List<BasicBlock> succPreds = preds.get(succ);
            if (succPreds == null || succPreds.size() != 1 || succPreds.get(0) != bb) continue;
            if (!succ.getPhis().isEmpty()) continue;

            bb.removeInst(br);
            for (Instruction inst : new ArrayList<>(succ.getInstructions())) {
                succ.removeInst(inst);
                bb.addInst(inst);
            }
            for (BasicBlock s2 : bb.getSuccessors()) {
                for (PhiInst phi : s2.getPhis()) {
                    phi.replaceIncomingBlock(succ, bb);
                }
            }
            fn.mutableBlocks().remove(succ);
            succ.setParent(null);
            return true;
        }
        return false;
    }

    private boolean eliminateEmptyTrampolines(Function fn) {
        Map<BasicBlock, List<BasicBlock>> preds = fn.computePredecessors();
        BasicBlock entry = fn.entryBlock();
        for (BasicBlock bb : new ArrayList<>(fn.getBlocks())) {
            if (bb == entry || bb.getParent() == null) continue;
            List<Instruction> insts = bb.getInstructions();
            if (insts.size() != 1 || !(insts.get(0) instanceof BrInst br)) continue;
            BasicBlock target = br.getTarget();
            if (target == bb) continue;

            List<BasicBlock> bbPreds = preds.get(bb);
            if (bbPreds == null || bbPreds.isEmpty()) continue;

            List<BasicBlock> targetPreds = preds.get(target);
            List<PhiInst> targetPhis = target.getPhis();

            // 若目标块含 Phi，检查是否存在前驱冲突（某 pred 既跳向 bb 又已直接跳向 target，且 Phi 值不等）
            if (!targetPhis.isEmpty()) {
                boolean conflict = false;
                for (BasicBlock p : bbPreds) {
                    if (targetPreds.contains(p)) {
                        for (PhiInst phi : targetPhis) {
                            Value vFromBb = phi.getIncomingValueForBlock(bb);
                            Value vFromP = phi.getIncomingValueForBlock(p);
                            if (vFromBb == null || !vFromBb.equals(vFromP)) {
                                conflict = true;
                                break;
                            }
                        }
                    }
                    if (conflict) break;
                }
                if (conflict) continue;

                // 安全更新 target 的所有 Phi
                for (PhiInst phi : targetPhis) {
                    Value valFromBb = phi.getIncomingValueForBlock(bb);
                    phi.removeIncoming(bb);
                    for (BasicBlock p : bbPreds) {
                        if (phi.getIncomingValueForBlock(p) == null) {
                            phi.addIncoming(p, valFromBb);
                        }
                    }
                }
            }

            for (BasicBlock p : bbPreds) {
                p.replaceSuccessor(bb, target);
            }
            fn.mutableBlocks().remove(bb);
            bb.setParent(null);
            return true;
        }
        return false;
    }
}
