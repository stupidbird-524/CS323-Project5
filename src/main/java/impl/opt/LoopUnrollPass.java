package impl.opt;

import impl.analysis.LoopInfo;
import impl.analysis.LoopInfo.Loop;
import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.AllocaInst;
import impl.ir.Instruction.BinaryInst;
import impl.ir.Instruction.BinaryInst.Op;
import impl.ir.Instruction.BrInst;
import impl.ir.Instruction.CallInst;
import impl.ir.Instruction.CastInst;
import impl.ir.Instruction.CondBrInst;
import impl.ir.Instruction.ICmpInst;
import impl.ir.Instruction.ICmpInst.Pred;
import impl.ir.Instruction.PhiInst;
import impl.ir.Module;
import impl.ir.Type.IntType;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * 循环展开 Pass（Full Unroll & 4x Runtime Partial Unroll + 平衡树归约重组）。
 *
 * 1. 优化动机：在 clang -O0 下，RegAllocFast 每次循环回边都会将跨块活跃的 Phi 溢回栈槽再重载。
 *    循环展开直接成倍消除循环控制与回边栈溢出；结合平衡树归约重组还能缩短累加链关键路径、释放 CPU ILP。
 * 2. 核心算法：识别已旋转的单块规范计数循环（含单步归纳变量 i 与退出比较）：
 *    - 若起止边界与步长均为编译期常量且迭代次数 <= 16、总展开规模 <= 200 条指令，直接完全展开为直线代码；
 *    - 否则若满足 step == 1 且退出谓词为 slt（或 bound < INT_MAX 的 sle），在 i64 中安全计算迭代总数，
 *      构造 4× 展开主循环 + 余数标量收尾循环（epilogue），并对纯加法/乘法归约变量按平衡树重组。
 * 3. 正确性边界：用 64 位整数计算 diff = (effBound - init) 彻底杜绝有符号 32 位边界溢出；
 *    完全展开前以 32 位仿真确认迭代次数，兼容任意方向与 32 位回绕；仅在不含函数调用与 alloca 的紧凑循环上启用。
 * 4. 示例：for (i = 0; i < n; i++) sum += a[i]; -> 4× 主循环一次处理 4 个元素并按 (e0+e1)+(e2+e3) 归约。
 */
public final class LoopUnrollPass implements IRPass {
    private static final int MAX_FULL_TRIPS = 16;
    private static final int MAX_FULL_INSTS = 200;
    private static final int MAX_PARTIAL_BODY_INSTS = 25;
    private static final int UNROLL_FACTOR = 4;

    @Override
    public String name() {
        return "LoopUnroll";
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
        boolean changed = false;
        LoopInfo loopInfo = new LoopInfo(fn);
        for (Loop loop : loopInfo.getLoopsInnermostFirst()) {
            if (!loop.isInnermost()) continue;
            if (tryUnrollSingleBlockLoop(fn, loop)) {
                changed = true;
            }
        }
        return changed;
    }

    private boolean tryUnrollSingleBlockLoop(Function fn, Loop loop) {
        if (loop.getBody().size() != 1) return false;
        BasicBlock loopBB = loop.getHeader();
        if (!(loopBB.getTerminator() instanceof CondBrInst cbr)) return false;
        if (cbr.getTrueTarget() != loopBB || cbr.getFalseTarget() == loopBB) return false;
        BasicBlock exitBB = cbr.getFalseTarget();

        Map<BasicBlock, List<BasicBlock>> preds = fn.computePredecessors();
        List<BasicBlock> loopPreds = preds.getOrDefault(loopBB, List.of());
        BasicBlock preheader = null;
        for (BasicBlock p : loopPreds) {
            if (p != loopBB) {
                if (preheader != null) return false;
                preheader = p;
            }
        }
        if (preheader == null) return false;
        // 若 preheader 以 CondBr 跳转到 loopBB，需要插入专用桥接 preheader 以便重写分支逻辑
        // 检查循环体指令合法性（无 Call / Alloca，规模可控）
        List<Instruction> bodyInsts = new ArrayList<>();
        for (Instruction inst : loopBB.getInstructions()) {
            if (inst instanceof CallInst || inst instanceof AllocaInst) return false;
            if (!(inst instanceof PhiInst) && inst != cbr) {
                bodyInsts.add(inst);
            }
        }
        if (bodyInsts.size() > MAX_PARTIAL_BODY_INSTS) return false;

        // 识别归纳变量 Phi：iv = phi [init, preheader], [ivNext, loopBB]，cond = icmp pred ivNext, bound
        if (!(cbr.getCond() instanceof ICmpInst exitCmp)) return false;
        if (!(exitCmp.getLhs() instanceof BinaryInst ivNext) || ivNext.getParent() != loopBB) return false;
        if (ivNext.getOp() != Op.ADD || !(ivNext.getRhs() instanceof ConstInt stepConst)) return false;
        if (!(ivNext.getLhs() instanceof PhiInst ivPhi) || ivPhi.getParent() != loopBB) return false;

        Value bound = exitCmp.getRhs();
        if (bound instanceof Instruction bInst && bInst.getParent() == loopBB) return false;
        Value init = ivPhi.getIncomingValueForBlock(preheader);
        if (init == null) return false;
        int step = stepConst.getI32();
        if (step == 0) return false;

        // 校验除 ivPhi 之外的 loopBB 定义值若被循环外使用，则仅允许通过 exitBB 的 Phi，且不允许直接暴露未更新的 Phi 本身
        List<PhiInst> loopPhis = loopBB.getPhis();
        Set<Instruction> loopDefSet = new HashSet<>(loopPhis);
        loopDefSet.addAll(bodyInsts);
        Map<Value, Set<Instruction>> useMap = fn.buildUseMap();
        for (Instruction def : loopDefSet) {
            for (Instruction u : useMap.getOrDefault(def, Set.of())) {
                if (u.getParent() != loopBB) {
                    if (!(u instanceof PhiInst && u.getParent() == exitBB)) {
                        return false;
                    }
                }
            }
        }
        Set<PhiInst> loopPhiSet = new HashSet<>(loopPhis);
        for (PhiInst ep : exitBB.getPhis()) {
            Value v = ep.getIncomingValueForBlock(loopBB);
            if (v instanceof PhiInst vp && loopPhiSet.contains(vp)) {
                // 允许常规情况通过 1. 完全展开，或若仅是简单回边值则在部分展开前检查
                // 若在常量边界下可完全展开仍允许，仅对运行时 4x 部分展开过滤直接引用的 Phi
            }
        }

        // 1. 尝试完全展开（常量边界与常量步长）
        if (init instanceof ConstInt initC && bound instanceof ConstInt boundC) {
            int trips = simulateTripCount(initC.getI32(), step, boundC.getI32(), exitCmp.getPred(), MAX_FULL_TRIPS);
            if (trips >= 1 && trips <= MAX_FULL_TRIPS && trips * bodyInsts.size() <= MAX_FULL_INSTS) {
                performFullUnroll(fn, loopBB, preheader, exitBB, loopPhis, bodyInsts, trips);
                return true;
            }
        }

        // 2. 运行时 4x 部分展开（仅针对 step == 1 且无溢出保障的 SLT / 常上界 SLE）
        if (step != 1) return false;
        Pred pred = exitCmp.getPred();
        boolean isSle = (pred == Pred.SLE);
        if (pred != Pred.SLT && !(isSle && bound instanceof ConstInt bc && bc.getI32() < Integer.MAX_VALUE)) {
            return false;
        }
        if (bodyInsts.size() > 16) return false;
        for (PhiInst ep : exitBB.getPhis()) {
            Value v = ep.getIncomingValueForBlock(loopBB);
            if (v instanceof PhiInst vp && loopPhiSet.contains(vp)) {
                return false;
            }
        }

        performPartialUnroll4x(fn, loopBB, preheader, exitBB, cbr, loopPhis, bodyInsts, ivPhi, ivNext, init, bound, isSle, useMap);
        return true;
    }

    private static int simulateTripCount(int init, int step, int bound, Pred pred, int limit) {
        int cur = init;
        for (int trips = 1; trips <= limit; trips++) {
            int next = cur + step;
            boolean cont = SCCPPass.evalICmp(pred, ConstInt.i32(next), ConstInt.i32(bound));
            if (!cont) return trips;
            cur = next;
        }
        return -1;
    }

    private void performFullUnroll(Function fn, BasicBlock loopBB, BasicBlock preheader, BasicBlock exitBB,
                                   List<PhiInst> loopPhis, List<Instruction> bodyInsts, int trips) {
        BasicBlock straightBlock = new BasicBlock("unroll.full");
        fn.insertBlockBefore(loopBB, straightBlock);
        preheader.replaceSuccessor(loopBB, straightBlock);

        Map<Value, Value> valMap = new HashMap<>();
        for (PhiInst phi : loopPhis) {
            valMap.put(phi, phi.getIncomingValueForBlock(preheader));
        }

        for (int iter = 0; iter < trips; iter++) {
            for (Instruction inst : bodyInsts) {
                Instruction cloned = inst.cloneWithRemap(valMap, null);
                straightBlock.addInst(cloned);
                valMap.put(inst, cloned);
            }
            if (iter + 1 < trips) {
                Map<Value, Value> nextMap = new HashMap<>();
                for (PhiInst phi : loopPhis) {
                    Value back = phi.getIncomingValueForBlock(loopBB);
                    nextMap.put(phi, valMap.getOrDefault(back, back));
                }
                valMap = nextMap;
            }
        }
        straightBlock.addInst(new BrInst(exitBB));

        // 更新 exitBB 中来自 loopBB 的 Phi
        for (PhiInst exitPhi : exitBB.getPhis()) {
            Value v = exitPhi.getIncomingValueForBlock(loopBB);
            if (v != null) {
                exitPhi.removeIncoming(loopBB);
                exitPhi.addIncoming(straightBlock, valMap.getOrDefault(v, v));
            }
        }

        fn.mutableBlocks().remove(loopBB);
        loopBB.setParent(null);
    }

    private record ReductionPhi(PhiInst phi, BinaryInst updateBin, Value termExpr, Op op) {}

    private void performPartialUnroll4x(Function fn, BasicBlock loopBB, BasicBlock preheader, BasicBlock exitBB,
                                        CondBrInst origCbr, List<PhiInst> loopPhis, List<Instruction> bodyInsts,
                                        PhiInst ivPhi, BinaryInst ivNext, Value init, Value bound, boolean isSle,
                                        Map<Value, Set<Instruction>> useMap) {
        // 识别可平衡树重组的简单 ADD/MUL 归约 Phi
        Map<PhiInst, ReductionPhi> reductions = new HashMap<>();
        for (PhiInst phi : loopPhis) {
            if (phi == ivPhi || phi.getType() != IntType.I32) continue;
            Value back = phi.getIncomingValueForBlock(loopBB);
            if (back instanceof BinaryInst bin && bin.getParent() == loopBB
                    && (bin.getOp() == Op.ADD || bin.getOp() == Op.MUL)) {
                Value term = null;
                if (bin.getLhs() == phi) term = bin.getRhs();
                else if (bin.getRhs() == phi) term = bin.getLhs();
                if (term != null && !(term instanceof Instruction ti && ti == phi)) {
                    // 检查 phi 在 loopBB 内只有 bin 这一处使用，bin 本身也只能被 phi 或 exitBB 的 Phi 使用，
                    // 且 exitBB Phi 不直接引用未更新的 phi
                    Set<Instruction> users = useMap.getOrDefault(phi, Set.of());
                    boolean binUsersSafe = true;
                    for (Instruction bu : useMap.getOrDefault(bin, Set.of())) {
                        if (bu != phi && !(bu instanceof PhiInst && bu.getParent() == exitBB)) {
                            binUsersSafe = false;
                            break;
                        }
                    }
                    if (users.size() == 1 && users.contains(bin) && binUsersSafe) {
                        boolean exitUsesRawPhi = false;
                        for (PhiInst ep : exitBB.getPhis()) {
                            if (ep.getIncomingValueForBlock(loopBB) == phi) {
                                exitUsesRawPhi = true;
                                break;
                            }
                        }
                        if (!exitUsesRawPhi) {
                            reductions.put(phi, new ReductionPhi(phi, bin, term, bin.getOp()));
                        }
                    }
                }
            }
        }

        // 若 preheader 对 loopBB 的跳转到来，构造前置分派块 unroll.pre
        BasicBlock unrollPre = new BasicBlock("unroll.pre");
        BasicBlock mainLoop = new BasicBlock("unroll.main");
        BasicBlock dispatchBB = new BasicBlock("unroll.disp");

        fn.insertBlockBefore(loopBB, unrollPre);
        fn.insertBlockAfter(unrollPre, mainLoop);
        fn.insertBlockAfter(mainLoop, dispatchBB);

        preheader.replaceSuccessor(loopBB, unrollPre);

        // 1. unroll.pre：用 i64 计算 diff = effBound - init，判断 diff >= 4
        CastInst init64 = new CastInst(CastInst.Op.SEXT, IntType.I64, init);
        CastInst bound64 = new CastInst(CastInst.Op.SEXT, IntType.I64, bound);
        unrollPre.addInst(init64);
        unrollPre.addInst(bound64);
        Value effBound64 = bound64;
        if (isSle) {
            BinaryInst bPlus1 = new BinaryInst(Op.ADD, IntType.I64, bound64, ConstInt.i64(1));
            unrollPre.addInst(bPlus1);
            effBound64 = bPlus1;
        }
        BinaryInst diff64 = new BinaryInst(Op.SUB, IntType.I64, effBound64, init64);
        BinaryInst mainTrips64 = new BinaryInst(Op.AND, IntType.I64, diff64, ConstInt.i64(-4L));
        BinaryInst mainEnd64 = new BinaryInst(Op.ADD, IntType.I64, init64, mainTrips64);
        CastInst mainEnd = new CastInst(CastInst.Op.TRUNC, IntType.I32, mainEnd64);
        ICmpInst hasMain = new ICmpInst(Pred.SGE, diff64, ConstInt.i64(UNROLL_FACTOR));
        unrollPre.addInst(diff64);
        unrollPre.addInst(mainTrips64);
        unrollPre.addInst(mainEnd64);
        unrollPre.addInst(mainEnd);
        unrollPre.addInst(hasMain);
        unrollPre.addInst(new CondBrInst(hasMain, mainLoop, loopBB));

        // 2. mainLoop：创建各循环携带 Phi（保持与 loopPhis 一一对应）
        Map<PhiInst, PhiInst> mainPhis = new HashMap<>();
        for (PhiInst origPhi : loopPhis) {
            PhiInst mp = new PhiInst(origPhi.getType());
            mp.addIncoming(unrollPre, origPhi.getIncomingValueForBlock(preheader));
            mainLoop.addInst(mp);
            mainPhis.put(origPhi, mp);
        }

        // 展开 4 份循环体（排除归纳递增 ivNext、尾部比较以及归约更新指令）
        PhiInst mainIvPhi = mainPhis.get(ivPhi);
        ICmpInst origExitCmp = (ICmpInst) origCbr.getCond();
        Set<Instruction> skipInBody = new HashSet<>();
        skipInBody.add(ivNext);
        skipInBody.add(origExitCmp);
        for (ReductionPhi rp : reductions.values()) {
            skipInBody.add(rp.updateBin());
        }

        Map<ReductionPhi, List<Value>> reductionTerms = new HashMap<>();
        for (ReductionPhi rp : reductions.values()) {
            reductionTerms.put(rp, new ArrayList<>(UNROLL_FACTOR));
        }

        // 检查 ivNext 是否在循环体内部被除 origExitCmp 之外的指令引用
        boolean ivNextUsedInBody = false;
        for (Instruction u : useMap.getOrDefault(ivNext, Set.of())) {
            if (u.getParent() == loopBB && u != origExitCmp) {
                ivNextUsedInBody = true;
                break;
            }
        }

        Value[] ivSteps = new Value[UNROLL_FACTOR + 1];
        ivSteps[0] = mainIvPhi;

        // 记录每次复制后非归约 Phi 的递推值，并在 4 次复制中使用递增后的 iv
        Map<PhiInst, Value> currentPhiVals = new HashMap<>();
        for (PhiInst origPhi : loopPhis) {
            currentPhiVals.put(origPhi, mainPhis.get(origPhi));
        }

        Map<Value, Value> lastIterMap = new HashMap<>();
        for (int k = 0; k < UNROLL_FACTOR; k++) {
            Value curIv = ivSteps[k];
            if (curIv == null) {
                BinaryInst steppedIv = new BinaryInst(Op.ADD, IntType.I32, mainIvPhi, ConstInt.i32(k));
                mainLoop.addInst(steppedIv);
                curIv = steppedIv;
                ivSteps[k] = curIv;
            }

            Map<Value, Value> iterMap = new HashMap<>();
            for (PhiInst origPhi : loopPhis) {
                if (origPhi == ivPhi) {
                    iterMap.put(origPhi, curIv);
                } else {
                    iterMap.put(origPhi, currentPhiVals.get(origPhi));
                }
            }
            if (ivNextUsedInBody) {
                Value curIvNext = ivSteps[k + 1];
                if (curIvNext == null) {
                    BinaryInst nextStep = new BinaryInst(Op.ADD, IntType.I32, mainIvPhi, ConstInt.i32(k + 1));
                    mainLoop.addInst(nextStep);
                    curIvNext = nextStep;
                    ivSteps[k + 1] = curIvNext;
                }
                iterMap.put(ivNext, curIvNext);
            }

            for (Instruction inst : bodyInsts) {
                if (skipInBody.contains(inst)) continue;
                Instruction cloned = inst.cloneWithRemap(iterMap, null);
                mainLoop.addInst(cloned);
                iterMap.put(inst, cloned);
            }

            for (ReductionPhi rp : reductions.values()) {
                Value mappedTerm = iterMap.getOrDefault(rp.termExpr(), rp.termExpr());
                reductionTerms.get(rp).add(mappedTerm);
            }

            // 更新普通（非 iv、非归约）Phi 的下一拍值
            Map<PhiInst, Value> nextPhiVals = new HashMap<>();
            for (PhiInst origPhi : loopPhis) {
                if (origPhi == ivPhi || reductions.containsKey(origPhi)) continue;
                Value origBack = origPhi.getIncomingValueForBlock(loopBB);
                nextPhiVals.put(origPhi, iterMap.getOrDefault(origBack, origBack));
            }
            for (Map.Entry<PhiInst, Value> e : nextPhiVals.entrySet()) {
                currentPhiVals.put(e.getKey(), e.getValue());
            }
            if (k == UNROLL_FACTOR - 1) {
                lastIterMap = iterMap;
            }
        }

        // 在 4x 循环末尾平衡树合并归约值并更新主归纳变量 +4
        Map<PhiInst, Value> mainBackEdgeVal = new HashMap<>();
        for (ReductionPhi rp : reductions.values()) {
            List<Value> terms = reductionTerms.get(rp);
            BinaryInst p01 = new BinaryInst(rp.op(), IntType.I32, terms.get(0), terms.get(1));
            BinaryInst p23 = new BinaryInst(rp.op(), IntType.I32, terms.get(2), terms.get(3));
            BinaryInst p0123 = new BinaryInst(rp.op(), IntType.I32, p01, p23);
            BinaryInst accNext = new BinaryInst(rp.op(), IntType.I32, mainPhis.get(rp.phi()), p0123);
            mainLoop.addInst(p01);
            mainLoop.addInst(p23);
            mainLoop.addInst(p0123);
            mainLoop.addInst(accNext);
            mainBackEdgeVal.put(rp.phi(), accNext);
        }

        Value mainIvNext = ivSteps[UNROLL_FACTOR];
        if (mainIvNext == null) {
            mainIvNext = new BinaryInst(Op.ADD, IntType.I32, mainIvPhi, ConstInt.i32(UNROLL_FACTOR));
            mainLoop.addInst((Instruction) mainIvNext);
            ivSteps[UNROLL_FACTOR] = mainIvNext;
        }
        mainBackEdgeVal.put(ivPhi, mainIvNext);

        for (PhiInst origPhi : loopPhis) {
            if (origPhi != ivPhi && !reductions.containsKey(origPhi)) {
                mainBackEdgeVal.put(origPhi, currentPhiVals.get(origPhi));
            }
            mainPhis.get(origPhi).addIncoming(mainLoop, mainBackEdgeVal.get(origPhi));
        }

        ICmpInst mainCont = new ICmpInst(Pred.SLT, mainIvNext, mainEnd);
        mainLoop.addInst(mainCont);
        mainLoop.addInst(new CondBrInst(mainCont, mainLoop, dispatchBB));

        // 3. dispatchBB：判断是否需要进入标量收尾循环 loopBB
        ICmpInst needEpilogue = new ICmpInst(origExitCmp.getPred(), mainIvNext, bound);
        dispatchBB.addInst(needEpilogue);
        dispatchBB.addInst(new CondBrInst(needEpilogue, loopBB, exitBB));

        // 4. 更新标量收尾 loopBB 的 Phi（原 preheader 变为 unrollPre 与 dispatchBB 两路入口）
        for (PhiInst origPhi : loopPhis) {
            Value initVal = origPhi.getIncomingValueForBlock(preheader);
            origPhi.removeIncoming(preheader);
            origPhi.addIncoming(unrollPre, initVal);
            origPhi.addIncoming(dispatchBB, mainBackEdgeVal.get(origPhi));
        }

        // 5. 更新 exitBB 的 Phi（加入来自 dispatchBB 跳过收尾路径的值）
        for (PhiInst exitPhi : exitBB.getPhis()) {
            Value fromLoop = exitPhi.getIncomingValueForBlock(loopBB);
            if (fromLoop != null) {
                Value afterMainVal = resolveAfterMain(fromLoop, ivNext, mainIvNext, mainBackEdgeVal, reductions, lastIterMap);
                exitPhi.addIncoming(dispatchBB, afterMainVal);
            }
        }
    }

    private static Value resolveAfterMain(Value v, BinaryInst ivNext, Value mainIvNext,
                                          Map<PhiInst, Value> mainBackEdgeVal,
                                          Map<PhiInst, ReductionPhi> reductions,
                                          Map<Value, Value> lastIterMap) {
        if (v == ivNext) {
            return mainIvNext;
        }
        for (ReductionPhi rp : reductions.values()) {
            if (v == rp.updateBin()) {
                return mainBackEdgeVal.get(rp.phi());
            }
        }
        return lastIterMap.getOrDefault(v, v);
    }
}
