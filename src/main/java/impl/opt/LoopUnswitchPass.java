package impl.opt;

import impl.analysis.DominatorTree;
import impl.analysis.LoopInfo;
import impl.analysis.LoopInfo.Loop;
import impl.ir.BasicBlock;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.AllocaInst;
import impl.ir.Instruction.BrInst;
import impl.ir.Instruction.CondBrInst;
import impl.ir.Instruction.PhiInst;
import impl.ir.Constant.ConstInt;
import impl.ir.Module;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * 受限循环外提分支 Pass（Loop Unswitching）。
 *
 * 1. 优化动机：当循环内部存在循环不变条件分支（如 if (mode > 0) ... else ...）时，
 *    将条件判断提到循环外部并复制精简后的双份循环，既消除热循环内分支与跨块栈溢出，
 *    也使两份子循环各自拥有干净的单块形态以继续触发 LoopRotate 与 LoopUnroll。
 * 2. 核心算法：在 IfConversion 前扫描小型、单入口、单回边自然循环，定位循环体内部的
 *    循环不变 CondBrInst（其两目标均在循环内）；于 preheader 处分叉，克隆循环体为真/假两份，
 *    分别为两份循环建立独立出口块并汇合逃逸值 Phi，最后调用 CFGSimplify 消除死分支。
 * 3. 正确性边界：cond 必须在 preheader 之前已定义（绝对不在零次循环前投机引入新计算或陷阱）；
 *    限制循环规模与函数内最大外提次数以防代码膨胀；确保循环外全部引用仅经单出口支配或 Phi 汇合。
 * 4. 示例：while (i < n) { if (d > 0) s += a; else s -= b; i++; }
 *    -> if (d > 0) while (...) { s += a; } else while (...) { s -= b; }，两路均可展开。
 */
public final class LoopUnswitchPass implements IRPass {
    private static final int MAX_LOOP_BLOCKS = 12;
    private static final int MAX_LOOP_INSTS = 50;
    private static final int MAX_FN_INSTS = 800;
    private static final int MAX_MODULE_INSTS = 10000;
    private static final int MAX_UNSWITCH_PER_FN = 2;

    @Override
    public String name() {
        return "LoopUnswitch";
    }

    @Override
    public boolean run(Module module) {
        boolean anyChanged = false;
        CFGSimplifyPass cfg = new CFGSimplifyPass();
        for (Function fn : module.getFunctions()) {
            if (!fn.isDeclaration()) {
                anyChanged |= runOnFunction(fn, module, cfg);
            }
        }
        return anyChanged;
    }

    private boolean runOnFunction(Function fn, Module module, CFGSimplifyPass cfg) {
        boolean anyChanged = false;
        for (int count = 0; count < MAX_UNSWITCH_PER_FN; count++) {
            if (fn.instructionCount() > MAX_FN_INSTS || module.totalInstructionCount() > MAX_MODULE_INSTS) {
                break;
            }
            LoopInfo loopInfo = new LoopInfo(fn);
            boolean didOne = false;
            for (Loop loop : loopInfo.getLoopsInnermostFirst()) {
                if (!loop.isInnermost()) continue;
                if (tryUnswitchLoop(fn, loop, cfg)) {
                    didOne = true;
                    anyChanged = true;
                    break;
                }
            }
            if (!didOne) break;
        }
        return anyChanged;
    }

    private boolean tryUnswitchLoop(Function fn, Loop loop, CFGSimplifyPass cfg) {
        if (loop.getBody().size() > MAX_LOOP_BLOCKS || loop.getLatches().size() != 1) return false;

        int loopInstCount = 0;
        for (BasicBlock bb : loop.getBody()) {
            for (Instruction inst : bb.getInstructions()) {
                if (inst instanceof AllocaInst) return false;
            }
            loopInstCount += bb.getInstructions().size();
        }
        if (loopInstCount > MAX_LOOP_INSTS) return false;

        Map<BasicBlock, List<BasicBlock>> preds = fn.computePredecessors();
        BasicBlock preheader = loop.getPreheader(preds);
        if (preheader == null) return false;

        List<BasicBlock> exits = loop.getExitBlocks();
        if (exits.isEmpty()) return false;

        // 寻找循环体内部的一个循环不变 CondBrInst（两个后继都在循环内）
        BasicBlock condBB = null;
        CondBrInst condBr = null;
        for (BasicBlock bb : loop.getBody()) {
            if (bb == loop.getHeader()) continue;
            if (bb.getTerminator() instanceof CondBrInst cbr) {
                if (!loop.getBody().contains(cbr.getTrueTarget())
                        || !loop.getBody().contains(cbr.getFalseTarget())) {
                    continue;
                }
                Value cond = cbr.getCond();
                if (cond instanceof ConstInt) continue;
                if (cond instanceof Instruction cInst && loop.getBody().contains(cInst.getParent())) {
                    continue;
                }
                condBB = bb;
                condBr = cbr;
                break;
            }
        }
        if (condBB == null) return false;

        Value invariantCond = condBr.getCond();

        // 检查循环内定义在循环外的使用情况：
        // 仅支持所有 exitBB 的前驱均在循环内，且循环外非 Phi 引用均被单一主出口支配
        DominatorTree dom = new DominatorTree(fn);
        Set<Instruction> loopDefs = new LinkedHashSet<>();
        for (BasicBlock bb : loop.getBody()) {
            loopDefs.addAll(bb.getInstructions());
        }
        Map<Value, Set<Instruction>> useMap = fn.buildUseMap();

        for (BasicBlock ex : exits) {
            for (BasicBlock p : preds.getOrDefault(ex, List.of())) {
                if (!loop.getBody().contains(p)) {
                    return false;
                }
            }
        }

        Set<BasicBlock> exitSet = new HashSet<>(exits);
        List<Instruction> escapingDefs = new ArrayList<>();
        for (Instruction def : loopDefs) {
            boolean hasOutsideDirectUse = false;
            for (Instruction u : useMap.getOrDefault(def, Set.of())) {
                BasicBlock uBB = u.getParent();
                if (loop.getBody().contains(uBB)) continue;
                if (u instanceof PhiInst && exitSet.contains(uBB)) {
                    // 检查 Phi 边是否都来自 loopBody
                    PhiInst p = (PhiInst) u;
                    for (int i = 0; i < p.getNumIncoming(); i++) {
                        if (p.getIncomingValue(i) == def && !loop.getBody().contains(p.getIncomingBlock(i))) {
                            return false;
                        }
                    }
                    continue;
                }
                // 其余外部直接引用：仅当 exits 只有一个公共出口且该出口支配 uBB 时可用 Phi 汇合
                if (exits.size() != 1 || !dom.dominates(exits.get(0), uBB)
                        || !dom.dominates(def.getParent(), exits.get(0))) {
                    return false;
                }
                hasOutsideDirectUse = true;
            }
            if (hasOutsideDirectUse) {
                escapingDefs.add(def);
            }
        }

        // 1. 克隆循环体作为 true 分支专用循环
        BasicBlock header = loop.getHeader();
        List<BasicBlock> origBodyBlocks = new ArrayList<>();
        for (BasicBlock origBB : fn.getBlocks()) {
            if (loop.getBody().contains(origBB)) {
                origBodyBlocks.add(origBB);
            }
        }
        Map<BasicBlock, BasicBlock> blockMapT = new HashMap<>();
        BasicBlock insertAnchor = exits.get(0);
        for (BasicBlock origBB : origBodyBlocks) {
            BasicBlock cloneBB = new BasicBlock("unsw.t." + origBB.getName());
            fn.insertBlockBefore(insertAnchor, cloneBB);
            blockMapT.put(origBB, cloneBB);
        }

        Map<Value, Value> valMapT = new HashMap<>();
        List<Instruction[]> clonePairs = new ArrayList<>();
        for (BasicBlock origBB : origBodyBlocks) {
            BasicBlock cloneBB = blockMapT.get(origBB);
            for (Instruction origInst : origBB.getInstructions()) {
                Instruction cloned = origInst.cloneWithRemap(valMapT, blockMapT);
                cloneBB.addInst(cloned);
                valMapT.put(origInst, cloned);
                clonePairs.add(new Instruction[] { origInst, cloned });
            }
        }
        // 二趟回填回边与 Phi 操作数
        for (Instruction[] pair : clonePairs) {
            Instruction orig = pair[0];
            Instruction cloned = pair[1];
            for (int i = 0; i < orig.getNumOperands(); i++) {
                Value op = orig.getOperand(i);
                cloned.setOperand(i, valMapT.getOrDefault(op, op));
            }
        }

        // 2. 在 true 克隆体中固定条件为 true，在原循环体中固定条件为 false
        BasicBlock clonedCondBB = blockMapT.get(condBB);
        CondBrInst clonedCondBr = (CondBrInst) valMapT.get(condBr);
        BasicBlock tBranchInClone = clonedCondBr.getTrueTarget();
        BasicBlock fBranchInClone = clonedCondBr.getFalseTarget();
        clonedCondBB.removeInst(clonedCondBr);
        clonedCondBB.addInst(new BrInst(tBranchInClone));
        if (fBranchInClone != tBranchInClone) {
            for (PhiInst phi : fBranchInClone.getPhis()) {
                phi.removeIncoming(clonedCondBB);
            }
        }

        BasicBlock tBranchInOrig = condBr.getTrueTarget();
        BasicBlock fBranchInOrig = condBr.getFalseTarget();
        condBB.removeInst(condBr);
        condBB.addInst(new BrInst(fBranchInOrig));
        if (tBranchInOrig != fBranchInOrig) {
            for (PhiInst phi : tBranchInOrig.getPhis()) {
                phi.removeIncoming(condBB);
            }
        }

        // 3. 在 preheader 处依据循环不变条件分派
        BrInst preBr = (BrInst) preheader.getTerminator();
        preheader.removeInst(preBr);
        preheader.addInst(new CondBrInst(invariantCond, blockMapT.get(header), header));

        // 4. 为每个 exit 块建立双版本独立退出着陆块并汇合 Phi
        for (BasicBlock ex : exits) {
            List<BasicBlock> origInPreds = new ArrayList<>();
            for (BasicBlock p : preds.getOrDefault(ex, List.of())) {
                if (loop.getBody().contains(p)) {
                    origInPreds.add(p);
                }
            }
            BasicBlock exitF = new BasicBlock("unsw.exit.f");
            BasicBlock exitT = new BasicBlock("unsw.exit.t");
            fn.insertBlockBefore(ex, exitF);
            fn.insertBlockBefore(ex, exitT);
            for (BasicBlock p : origInPreds) {
                p.replaceSuccessor(ex, exitF);
                blockMapT.get(p).replaceSuccessor(ex, exitT);
            }
            exitF.addInst(new BrInst(ex));
            exitT.addInst(new BrInst(ex));

            for (PhiInst phi : ex.getPhis()) {
                if (origInPreds.size() == 1) {
                    BasicBlock p = origInPreds.get(0);
                    Value vF = phi.getIncomingValueForBlock(p);
                    Value vT = valMapT.getOrDefault(vF, vF);
                    phi.removeIncoming(p);
                    phi.addIncoming(exitF, vF);
                    phi.addIncoming(exitT, vT);
                } else {
                    PhiInst pF = new PhiInst(phi.getType());
                    PhiInst pT = new PhiInst(phi.getType());
                    for (BasicBlock p : origInPreds) {
                        Value vF = phi.getIncomingValueForBlock(p);
                        Value vT = valMapT.getOrDefault(vF, vF);
                        pF.addIncoming(p, vF);
                        pT.addIncoming(blockMapT.get(p), vT);
                        phi.removeIncoming(p);
                    }
                    exitF.addFirst(pF);
                    exitT.addFirst(pT);
                    phi.addIncoming(exitF, pF);
                    phi.addIncoming(exitT, pT);
                }
            }

            if (exits.size() == 1 && !escapingDefs.isEmpty()) {
                for (Instruction def : escapingDefs) {
                    PhiInst escPhi = new PhiInst(def.getType());
                    escPhi.addIncoming(exitF, def);
                    escPhi.addIncoming(exitT, valMapT.getOrDefault(def, def));
                    ex.addFirst(escPhi);
                    for (Instruction u : new ArrayList<>(useMap.getOrDefault(def, Set.of()))) {
                        if (u instanceof PhiInst && u.getParent() == ex) continue;
                        if (!loop.getBody().contains(u.getParent()) && !blockMapT.containsValue(u.getParent())) {
                            u.replaceOperand(def, escPhi);
                        }
                    }
                }
            }
        }

        // 5. 立即清理双版本中的死分支并化简 CFG
        cfg.runOnFunction(fn);
        return true;
    }
}
