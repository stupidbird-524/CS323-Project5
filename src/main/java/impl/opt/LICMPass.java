package impl.opt;

import impl.analysis.AliasAnalysis;
import impl.analysis.AliasAnalysis.AliasResult;
import impl.analysis.AliasAnalysis.SideEffectInfo;
import impl.analysis.LoopInfo;
import impl.analysis.LoopInfo.Loop;
import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Constant.GlobalVar;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.AllocaInst;
import impl.ir.Instruction.BinaryInst;
import impl.ir.Instruction.BrInst;
import impl.ir.Instruction.CallInst;
import impl.ir.Instruction.CondBrInst;
import impl.ir.Instruction.GetElementPtrInst;
import impl.ir.Instruction.LoadInst;
import impl.ir.Instruction.MemCpyInst;
import impl.ir.Instruction.MemSetInst;
import impl.ir.Instruction.PhiInst;
import impl.ir.Instruction.StoreInst;
import impl.ir.Module;
import impl.ir.Type.IntType;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * 循环不变量外提与标量提升 Pass（LICM & Loop Scalar Promotion + Loop Rotation）。
 *
 * 1. 优化动机：将循环内反复计算但结果不变的表达式、外维数组行地址 GEP、无别名冲突的只读内存 load
 *    外提至 Preheader；并将循环内反复读写的单一不变地址（如全局变量或固定元素）提升到循环内 SSA 寄存器，
 *    出口写回一次，彻底消除热循环内存访问。同时提供循环旋转将顶检 while 转为底检，减少热路径跳转。
 * 2. 核心算法：由内向外遍历自然循环：
 *    （1）构造专用 Preheader 块并更新 header Phi；
 *    （2）不动点外提循环不变纯指令（含已知非零/-1 除数的 sdiv/srem）及安全只读 load；
 *    （3）若循环内存在对某循环不变 i32 地址的反复读写且无别名冲突，借临时 entry alloca + 出口写回
 *        转为后续 Mem2Reg 可直接提升的 SSA 寄存器；
 *    （4）LoopRotate 将仅含纯条件计算的顶部 header 旋转为守卫 + 循环尾条件判断。
 * 3. 正确性边界：绝不投机外提非常量除数的 sdiv/srem 或可能因零次迭代越界的 load；
 *    循环标量提升前为所有共享出口插入专用退出着陆块，确保仅经本循环退出时写回原地址。
 * 4. 示例：for k { c[i][j] += a[i][k] * b[k][j]; } -> &a[i] 外提到 Preheader，c[i][j] 提升为循环内累加 Phi。
 */
public final class LICMPass implements IRPass {

    @Override
    public String name() {
        return "LICM";
    }

    @Override
    public boolean run(Module module) {
        Map<Function, SideEffectInfo> sideEffects = AliasAnalysis.analyzeModule(module);
        boolean anyChanged = false;
        for (Function fn : module.getFunctions()) {
            if (!fn.isDeclaration()) {
                anyChanged |= runOnFunction(fn, sideEffects);
            }
        }
        return anyChanged;
    }

    private boolean runOnFunction(Function fn, Map<Function, SideEffectInfo> sideEffects) {
        LoopInfo loopInfo = new LoopInfo(fn);
        if (loopInfo.getLoopsInnermostFirst().isEmpty()) return false;

        AliasAnalysis aa = new AliasAnalysis(fn);
        boolean changed = false;

        for (Loop loop : loopInfo.getLoopsInnermostFirst()) {
            BasicBlock preheader = ensurePreheader(fn, loop);
            if (preheader == null) continue;
            changed |= hoistInvariants(loop, preheader, aa, sideEffects);
            changed |= promoteScalarMemory(fn, loop, preheader, aa, sideEffects);
        }
        return changed;
    }

    public static BasicBlock ensurePreheader(Function fn, Loop loop) {
        Map<BasicBlock, List<BasicBlock>> preds = fn.computePredecessors();
        BasicBlock header = loop.getHeader();
        List<BasicBlock> extPreds = new ArrayList<>();
        for (BasicBlock p : preds.getOrDefault(header, List.of())) {
            if (!loop.getBody().contains(p)) {
                extPreds.add(p);
            }
        }
        if (extPreds.isEmpty()) return null;
        if (extPreds.size() == 1 && extPreds.get(0).getTerminator() instanceof BrInst) {
            return extPreds.get(0);
        }

        BasicBlock preheader = new BasicBlock("loop.preheader");
        fn.insertBlockBefore(header, preheader);
        for (BasicBlock ext : extPreds) {
            ext.replaceSuccessor(header, preheader);
        }
        preheader.addInst(new BrInst(header));

        // 同步更新所有外层循环的 body 包含新插入的 preheader
        for (Loop p = loop.getParent(); p != null; p = p.getParent()) {
            p.getBody().add(preheader);
        }

        // 将 header 的所有 Phi 中来自 extPreds 的入口合并到 preheader
        for (PhiInst phi : header.getPhis()) {
            Value firstVal = null;
            boolean allSame = true;
            List<Value> extVals = new ArrayList<>(extPreds.size());
            for (BasicBlock ext : extPreds) {
                Value v = phi.getIncomingValueForBlock(ext);
                extVals.add(v);
                if (firstVal == null) firstVal = v;
                else if (!firstVal.equals(v)) allSame = false;
            }
            for (BasicBlock ext : extPreds) {
                phi.removeIncoming(ext);
            }
            if (allSame) {
                phi.addIncoming(preheader, firstVal);
            } else {
                PhiInst prePhi = new PhiInst(phi.getType());
                for (int i = 0; i < extPreds.size(); i++) {
                    prePhi.addIncoming(extPreds.get(i), extVals.get(i));
                }
                preheader.addFirst(prePhi);
                phi.addIncoming(preheader, prePhi);
            }
        }
        return preheader;
    }

    private boolean hoistInvariants(Loop loop, BasicBlock preheader,
                                    AliasAnalysis aa, Map<Function, SideEffectInfo> sideEffects) {
        boolean changed = false;
        boolean roundChanged;
        do {
            roundChanged = false;
            for (BasicBlock bb : new ArrayList<>(loop.getBody())) {
                for (Instruction inst : new ArrayList<>(bb.getInstructions())) {
                    if (inst.isTerminator() || inst instanceof PhiInst || inst instanceof AllocaInst) {
                        continue;
                    }
                    if (!operandsLoopInvariant(inst, loop)) continue;

                    if (isSafeInvariantPure(inst, sideEffects)) {
                        bb.removeInst(inst);
                        preheader.addBeforeTerminator(inst);
                        roundChanged = true;
                        changed = true;
                    } else if (inst instanceof LoadInst load
                            && isSafeSpeculativeLoad(load, loop)
                            && !loopModifiesPtr(loop, load.getPtr(), aa, sideEffects)) {
                        bb.removeInst(load);
                        preheader.addBeforeTerminator(load);
                        roundChanged = true;
                        changed = true;
                    }
                }
            }
        } while (roundChanged);
        return changed;
    }

    private static boolean operandsLoopInvariant(Instruction inst, Loop loop) {
        for (Value op : inst.getOperands()) {
            if (op instanceof Instruction def && loop.getBody().contains(def.getParent())) {
                return false;
            }
        }
        return true;
    }

    private static boolean isSafeInvariantPure(Instruction inst, Map<Function, SideEffectInfo> sideEffects) {
        if (inst instanceof BinaryInst bin) {
            if (!bin.getOp().mayTrap()) return true;
            return bin.getRhs() instanceof ConstInt rc && rc.getI32() != 0 && rc.getI32() != -1;
        }
        if (inst instanceof CallInst call) {
            SideEffectInfo info = sideEffects.get(call.getCallee());
            return info != null && info.isPure();
        }
        return inst.isPure();
    }

    private static boolean isSafeSpeculativeLoad(LoadInst load, Loop loop) {
        if (load.getParent() == loop.getHeader()) {
            return true;
        }
        return isProvablyDereferenceableObject(load.getPtr());
    }

    private static boolean isProvablyDereferenceableObject(Value ptr) {
        Value cur = ptr;
        while (cur instanceof GetElementPtrInst gep) {
            for (int i = 0; i < gep.getNumIndices(); i++) {
                if (!(gep.getIndex(i) instanceof ConstInt)) {
                    return false;
                }
            }
            cur = gep.getBasePtr();
        }
        return cur instanceof GlobalVar || cur instanceof AllocaInst;
    }

    private static boolean loopModifiesPtr(Loop loop, Value ptr,
                                         AliasAnalysis aa, Map<Function, SideEffectInfo> sideEffects) {
        for (BasicBlock bb : loop.getBody()) {
            for (Instruction inst : bb.getInstructions()) {
                if (inst instanceof StoreInst s) {
                    if (aa.alias(s.getPtr(), ptr) != AliasResult.NO_ALIAS) return true;
                } else if (inst instanceof MemSetInst ms) {
                    if (aa.alias(ms.getDestPtr(), ptr) != AliasResult.NO_ALIAS) return true;
                } else if (inst instanceof MemCpyInst mc) {
                    if (aa.alias(mc.getDestPtr(), ptr) != AliasResult.NO_ALIAS) return true;
                } else if (inst instanceof CallInst call) {
                    if (aa.callMayModify(call, ptr, sideEffects)) return true;
                }
            }
        }
        return false;
    }

    private boolean promoteScalarMemory(Function fn, Loop loop, BasicBlock preheader,
                                        AliasAnalysis aa, Map<Function, SideEffectInfo> sideEffects) {
        // 收集循环内所有对 loop-invariant i32 指针的 StoreInst 候选
        List<Value> candidatePtrs = new ArrayList<>();
        for (BasicBlock bb : loop.getBody()) {
            for (Instruction inst : bb.getInstructions()) {
                if (inst instanceof StoreInst s && s.getVal().getType() == IntType.I32) {
                    Value ptr = s.getPtr();
                    if (!(ptr instanceof Instruction def && loop.getBody().contains(def.getParent()))
                            && isSafeForPromotion(ptr, loop, preheader, aa)) {
                        boolean already = false;
                        for (Value c : candidatePtrs) {
                            if (aa.alias(c, ptr) == AliasResult.MUST_ALIAS) {
                                already = true;
                                break;
                            }
                        }
                        if (!already) candidatePtrs.add(ptr);
                    }
                }
            }
        }
        if (candidatePtrs.isEmpty()) return false;

        boolean changed = false;
        for (Value ptr : candidatePtrs) {
            List<BasicBlock> exits = loop.getExitBlocks();
            if (exits.isEmpty()) continue;
            if (!canPromoteInLoop(loop, ptr, aa, sideEffects)) continue;

            // 为每个有外部前驱的 exit 块创建专用退出着陆块，确保只在从本循环退出时写回
            List<BasicBlock> writebackBlocks = ensureDedicatedExitBlocks(fn, loop, exits);

            AllocaInst tmp = new AllocaInst(IntType.I32);
            fn.entryBlock().addFirst(tmp);

            LoadInst initLoad = new LoadInst(IntType.I32, ptr);
            StoreInst initStore = new StoreInst(initLoad, tmp);
            preheader.addBeforeTerminator(initLoad);
            preheader.addBeforeTerminator(initStore);

            for (BasicBlock bb : loop.getBody()) {
                for (Instruction inst : new ArrayList<>(bb.getInstructions())) {
                    if (inst instanceof LoadInst l && l.getLoadType() == IntType.I32
                            && aa.alias(l.getPtr(), ptr) == AliasResult.MUST_ALIAS) {
                        LoadInst newL = new LoadInst(IntType.I32, tmp);
                        bb.insertBefore(l, newL);
                        fn.replaceAllUsesWith(l, newL);
                        l.removeFromParent();
                    } else if (inst instanceof StoreInst s && s.getVal().getType() == IntType.I32
                            && aa.alias(s.getPtr(), ptr) == AliasResult.MUST_ALIAS) {
                        StoreInst newS = new StoreInst(s.getVal(), tmp);
                        bb.insertBefore(s, newS);
                        s.removeFromParent();
                    }
                }
            }

            for (BasicBlock wb : writebackBlocks) {
                LoadInst finalLoad = new LoadInst(IntType.I32, tmp);
                StoreInst finalStore = new StoreInst(finalLoad, ptr);
                wb.addBeforeNonPhis(finalStore);
                wb.insertBefore(finalStore, finalLoad);
            }
            changed = true;
        }
        return changed;
    }

    private static boolean isSafeForPromotion(Value ptr, Loop loop, BasicBlock preheader, AliasAnalysis aa) {
        if (isProvablyDereferenceableObject(ptr)) return true;
        // 若该地址在 preheader 中已经被加载/写入过（例如矩阵乘外层清零 c[i][j]=0），则必定可安全解引用
        for (Instruction inst : preheader.getInstructions()) {
            if (inst instanceof LoadInst l && aa.alias(l.getPtr(), ptr) == AliasResult.MUST_ALIAS) return true;
            if (inst instanceof StoreInst s && aa.alias(s.getPtr(), ptr) == AliasResult.MUST_ALIAS) return true;
        }
        return false;
    }

    private static boolean canPromoteInLoop(Loop loop, Value ptr,
                                            AliasAnalysis aa, Map<Function, SideEffectInfo> sideEffects) {
        int accessCount = 0;
        for (BasicBlock bb : loop.getBody()) {
            for (Instruction inst : bb.getInstructions()) {
                if (inst instanceof LoadInst l) {
                    AliasResult ar = aa.alias(l.getPtr(), ptr);
                    if (ar == AliasResult.MAY_ALIAS) return false;
                    if (ar == AliasResult.MUST_ALIAS) {
                        if (l.getLoadType() != IntType.I32) return false;
                        accessCount++;
                    }
                } else if (inst instanceof StoreInst s) {
                    AliasResult ar = aa.alias(s.getPtr(), ptr);
                    if (ar == AliasResult.MAY_ALIAS) return false;
                    if (ar == AliasResult.MUST_ALIAS) {
                        if (s.getVal().getType() != IntType.I32) return false;
                        accessCount++;
                    }
                } else if (inst instanceof MemSetInst ms) {
                    if (aa.alias(ms.getDestPtr(), ptr) != AliasResult.NO_ALIAS) return false;
                } else if (inst instanceof MemCpyInst mc) {
                    if (aa.alias(mc.getDestPtr(), ptr) != AliasResult.NO_ALIAS
                            || aa.alias(mc.getSrcPtr(), ptr) != AliasResult.NO_ALIAS) {
                        return false;
                    }
                } else if (inst instanceof CallInst call) {
                    if (aa.callMayModify(call, ptr, sideEffects) || aa.callMayRead(call, ptr, sideEffects)) {
                        return false;
                    }
                }
            }
        }
        return accessCount >= 1;
    }

    private static List<BasicBlock> ensureDedicatedExitBlocks(Function fn, Loop loop, List<BasicBlock> exits) {
        Map<BasicBlock, List<BasicBlock>> preds = fn.computePredecessors();
        List<BasicBlock> writebackBlocks = new ArrayList<>();
        for (BasicBlock exit : exits) {
            List<BasicBlock> inLoopPreds = new ArrayList<>();
            boolean hasOutLoopPred = false;
            for (BasicBlock p : preds.getOrDefault(exit, List.of())) {
                if (loop.getBody().contains(p)) inLoopPreds.add(p);
                else hasOutLoopPred = true;
            }
            if (!hasOutLoopPred) {
                writebackBlocks.add(exit);
                continue;
            }
            BasicBlock landing = new BasicBlock("loop.exit.wb");
            fn.insertBlockBefore(exit, landing);
            for (BasicBlock p : inLoopPreds) {
                p.replaceSuccessor(exit, landing);
            }
            landing.addInst(new BrInst(exit));
            for (Loop anc = loop.getParent(); anc != null; anc = anc.getParent()) {
                anc.getBody().add(landing);
            }
            for (PhiInst phi : exit.getPhis()) {
                Value first = null;
                boolean same = true;
                List<Value> vals = new ArrayList<>(inLoopPreds.size());
                for (BasicBlock p : inLoopPreds) {
                    Value v = phi.getIncomingValueForBlock(p);
                    vals.add(v);
                    if (first == null) first = v;
                    else if (!first.equals(v)) same = false;
                }
                for (BasicBlock p : inLoopPreds) {
                    phi.removeIncoming(p);
                }
                if (same) {
                    phi.addIncoming(landing, first);
                } else {
                    PhiInst lPhi = new PhiInst(phi.getType());
                    for (int i = 0; i < inLoopPreds.size(); i++) {
                        lPhi.addIncoming(inLoopPreds.get(i), vals.get(i));
                    }
                    landing.addFirst(lPhi);
                    phi.addIncoming(landing, lPhi);
                }
            }
            writebackBlocks.add(landing);
        }
        return writebackBlocks;
    }

    // ==================== 循环旋转 Pass 辅助入口 ====================

    public static final class LoopRotatePass implements IRPass {
        @Override
        public String name() {
            return "LoopRotate";
        }

        @Override
        public boolean run(Module module) {
            boolean anyChanged = false;
            for (Function fn : module.getFunctions()) {
                if (!fn.isDeclaration()) {
                    anyChanged |= rotateFunctionLoops(fn);
                }
            }
            return anyChanged;
        }

        private boolean rotateFunctionLoops(Function fn) {
            boolean changed = false;
            LoopInfo loopInfo = new LoopInfo(fn);
            for (Loop loop : loopInfo.getLoopsInnermostFirst()) {
                if (tryRotateLoop(fn, loop)) {
                    changed = true;
                }
            }
            return changed;
        }

        private boolean tryRotateLoop(Function fn, Loop loop) {
            if (loop.getLatches().size() != 1) return false;
            BasicBlock header = loop.getHeader();
            BasicBlock latch = loop.getLatches().get(0);
            if (header == latch) return false;
            if (!(latch.getTerminator() instanceof BrInst)) return false;
            if (!(header.getTerminator() instanceof CondBrInst cbr)) return false;

            BasicBlock bodyTarget;
            BasicBlock exitTarget;
            boolean bodyOnTrue;
            if (loop.getBody().contains(cbr.getTrueTarget()) && !loop.getBody().contains(cbr.getFalseTarget())) {
                bodyTarget = cbr.getTrueTarget();
                exitTarget = cbr.getFalseTarget();
                bodyOnTrue = true;
            } else if (loop.getBody().contains(cbr.getFalseTarget()) && !loop.getBody().contains(cbr.getTrueTarget())) {
                bodyTarget = cbr.getFalseTarget();
                exitTarget = cbr.getTrueTarget();
                bodyOnTrue = false;
            } else {
                return false;
            }

            Map<BasicBlock, List<BasicBlock>> preds = fn.computePredecessors();
            List<BasicBlock> exitPreds = preds.getOrDefault(exitTarget, List.of());
            if (exitPreds.size() != 1 || exitPreds.get(0) != header) return false;

            // header 只能含 Phi 及 <= 10 条纯无陷阱指令，且非 Phi 指令不能被循环体使用
            List<Instruction> headerNonPhis = new ArrayList<>();
            for (Instruction inst : header.getInstructions()) {
                if (inst instanceof PhiInst || inst == cbr) continue;
                if (!inst.isPure()) return false;
                if (inst instanceof BinaryInst b && b.getOp().mayTrap()) return false;
                headerNonPhis.add(inst);
            }
            if (headerNonPhis.size() > 10) return false;

            Set<Instruction> headerNonPhiSet = new HashSet<>(headerNonPhis);
            for (BasicBlock bb : loop.getBody()) {
                if (bb == header) continue;
                for (Instruction inst : bb.getInstructions()) {
                    for (Value op : inst.getOperands()) {
                        if (op instanceof Instruction def && headerNonPhiSet.contains(def)) {
                            return false;
                        }
                    }
                }
            }

            BasicBlock preheader = ensurePreheader(fn, loop);
            if (preheader == null) return false;

            // 构造 preheader 与 latch 的值重映射表
            List<PhiInst> headerPhis = header.getPhis();
            Map<Value, Value> initMap = new HashMap<>();
            Map<Value, Value> backMap = new HashMap<>();
            for (PhiInst phi : headerPhis) {
                initMap.put(phi, phi.getIncomingValueForBlock(preheader));
                backMap.put(phi, phi.getIncomingValueForBlock(latch));
            }

            // 在 preheader 和 latch 克隆 header 的非 Phi 条件计算指令
            BrInst preBr = (BrInst) preheader.getTerminator();
            for (Instruction inst : headerNonPhis) {
                Instruction initClone = inst.cloneWithRemap(initMap, null);
                preheader.insertBefore(preBr, initClone);
                initMap.put(inst, initClone);

                Instruction backClone = inst.cloneWithRemap(backMap, null);
                latch.addBeforeTerminator(backClone);
                backMap.put(inst, backClone);
            }

            Value condInit = initMap.getOrDefault(cbr.getCond(), cbr.getCond());
            Value condBack = backMap.getOrDefault(cbr.getCond(), cbr.getCond());

            // 若 exitTarget 或后续块使用了 header 中定义的值，在 exitTarget 顶部建 Phi 汇合
            Set<Instruction> headerDefs = new LinkedHashSet<>(headerPhis);
            headerDefs.addAll(headerNonPhis);
            Map<Value, PhiInst> exitRewrittenPhis = new HashMap<>();

            // 先更新 exitTarget 已有的 Phi（将来自 header 的条目拆为 preheader 与 latch）
            for (PhiInst exitPhi : exitTarget.getPhis()) {
                Value fromHeader = exitPhi.getIncomingValueForBlock(header);
                if (fromHeader != null) {
                    exitPhi.removeIncoming(header);
                    exitPhi.addIncoming(preheader, initMap.getOrDefault(fromHeader, fromHeader));
                    exitPhi.addIncoming(latch, backMap.getOrDefault(fromHeader, fromHeader));
                }
            }

            // 扫描所有循环外指令对 headerDefs 的直接引用（不包括已更新的 exitTarget Phis）
            Map<Value, Set<Instruction>> useMap = fn.buildUseMap();
            for (Instruction def : headerDefs) {
                Set<Instruction> users = useMap.getOrDefault(def, Set.of());
                List<Instruction> outsideUsers = new ArrayList<>();
                for (Instruction u : users) {
                    if (!loop.getBody().contains(u.getParent())) {
                        outsideUsers.add(u);
                    }
                }
                if (!outsideUsers.isEmpty()) {
                    PhiInst exitPhi = exitRewrittenPhis.computeIfAbsent(def, k -> {
                        PhiInst p = new PhiInst(def.getType());
                        p.addIncoming(preheader, initMap.getOrDefault(def, def));
                        p.addIncoming(latch, backMap.getOrDefault(def, def));
                        exitTarget.addFirst(p);
                        return p;
                    });
                    for (Instruction u : outsideUsers) {
                        u.replaceOperand(def, exitPhi);
                    }
                }
            }

            // 改写 preheader 与 latch 的终结指令，并将 header 转为纯 Phi + br bodyTarget
            preheader.removeInst(preBr);
            preheader.addInst(bodyOnTrue
                    ? new CondBrInst(condInit, header, exitTarget)
                    : new CondBrInst(condInit, exitTarget, header));

            BrInst latchBr = (BrInst) latch.getTerminator();
            latch.removeInst(latchBr);
            latch.addInst(bodyOnTrue
                    ? new CondBrInst(condBack, header, exitTarget)
                    : new CondBrInst(condBack, exitTarget, header));

            for (Instruction inst : headerNonPhis) {
                header.removeInst(inst);
            }
            header.removeInst(cbr);
            header.addInst(new BrInst(bodyTarget));
            return true;
        }
    }
}
