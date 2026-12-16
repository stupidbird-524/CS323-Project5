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
import impl.ir.Instruction.LoadInst;
import impl.ir.Instruction.PhiInst;
import impl.ir.Instruction.StoreInst;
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
 * 自适应循环展开 Pass（完全展开、标量/向量主循环、平衡树归约重组）。
 *
 * 1. 优化动机：在 clang -O0 下，RegAllocFast 每次循环回边都会将跨块活跃的 Phi 溢回栈槽再重载。
 *    循环展开直接成倍消除循环控制与回边栈溢出；结合平衡树归约重组还能缩短累加链关键路径、释放 CPU ILP。
 * 2. 核心算法：识别已旋转的单块规范计数循环（严格验证退出比较所用 ivNext 就是归纳 Phi 的回边值）：
 *    - 常量起止边界且迭代次数 <= 16、总展开规模 <= 200 时完全展开；
 *    - 运行时根据展开后指令数、活跃循环变量、访存次数、是否含除法及依赖链情况在 {1, 2, 4, 8}
 *      中选择标量展开因子；若可向量化则一次处理 8/16 项，二者共用 i64 行程计算和标量尾部。
 * 3. 正确性边界：严格检查 ivPhi.getIncomingValueForBlock(loopBB) == ivNext；
 *    用 i64 计算 diff = effBound - init 防止 32 位溢出；不强行拆分有交叉依赖的归约链。
 * 4. 示例：极简求和循环选 8x（仅 1 次回边），中等循环选 4x，含动态除法循环降至 2x/4x。
 */
public final class LoopUnrollPass implements IRPass {
    private static final int MAX_FULL_TRIPS = 16;
    private static final int MAX_FULL_INSTS = 200;
    private static final int MAX_PARTIAL_BODY_INSTS = 28;
    private static final int MAX_UNROLLED_MAIN_INSTS = 72;
    private final boolean vectorize;

    public LoopUnrollPass() {
        this(true);
    }

    LoopUnrollPass(boolean vectorize) {
        this.vectorize = vectorize;
    }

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
            if (!loop.isInnermost() || loop.getBody().size() != 1) continue;
            changed |= reassociateSums(fn, loop.getHeader());
            changed |= tryUnrollSingleBlockLoop(fn, loop);
        }
        return changed;
    }

    /** 将 ((s+x)-y)+z 规范化为 s+((x-y)+z)，仅重排没有其他使用者的 i32 加减链。 */
    private static boolean reassociateSums(Function fn, BasicBlock bb) {
        if (bb.getInstructions().size() > MAX_PARTIAL_BODY_INSTS + 10) return false;
        boolean changed = false;
        Map<Value, Set<Instruction>> uses = fn.buildUseMap();
        for (PhiInst phi : bb.getPhis()) {
            if (phi.getType() != IntType.I32 || !(phi.getIncomingValueForBlock(bb) instanceof BinaryInst last)
                    || last.getParent() != bb || last.getOperands().contains(phi)) continue;
            List<BinaryInst> chain = new ArrayList<>();
            List<Value> terms = new ArrayList<>();
            Value cur = phi;
            while (cur != last) {
                Set<Instruction> users = uses.getOrDefault(cur, Set.of());
                if (users.size() != 1 || !(users.iterator().next() instanceof BinaryInst next)
                        || next.getParent() != bb || (next.getOp() != Op.ADD && next.getOp() != Op.SUB)) break;
                if (next.getOp() == Op.SUB && next.getLhs() != cur) break;
                Value term = next.getLhs() == cur ? next.getRhs() : next.getLhs();
                if (term == cur) break;
                terms.add(term);
                chain.add(next);
                cur = next;
            }
            if (cur != last || chain.size() < 2) continue;
            Value total = terms.get(0);
            for (int k = 1; k < chain.size(); k++) {
                Op op = chain.get(k).getOp() == chain.get(0).getOp() ? Op.ADD : Op.SUB;
                BinaryInst next = new BinaryInst(op, IntType.I32, total, terms.get(k));
                bb.insertBefore(last, next);
                total = next;
            }
            BinaryInst sum = new BinaryInst(chain.get(0).getOp(), IntType.I32, phi, total);
            bb.insertBefore(last, sum);
            fn.replaceAllUsesWith(last, sum);
            for (BinaryInst inst : chain) inst.removeFromParent();
            changed = true;
        }
        return changed;
    }

    private boolean tryUnrollSingleBlockLoop(Function fn, Loop loop) {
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

        List<Instruction> bodyInsts = new ArrayList<>();
        for (Instruction inst : loopBB.getInstructions()) {
            if (inst instanceof CallInst || inst instanceof AllocaInst) return false;
            if (!(inst instanceof PhiInst) && inst != cbr) {
                bodyInsts.add(inst);
            }
        }
        if (bodyInsts.size() > MAX_PARTIAL_BODY_INSTS) return false;

        // 识别归纳变量 Phi 与退出比较（支持 ivNext 在左或右）
        if (!(cbr.getCond() instanceof ICmpInst exitCmp)) return false;
        BinaryInst ivNext = null;
        Value bound = null;
        Pred pred = exitCmp.getPred();
        if (exitCmp.getLhs() instanceof BinaryInst lb && lb.getParent() == loopBB
                && lb.getOp() == Op.ADD && lb.getRhs() instanceof ConstInt
                && lb.getLhs() instanceof PhiInst lp && lp.getParent() == loopBB
                && lp.getIncomingValueForBlock(loopBB) == lb) {
            ivNext = lb;
            bound = exitCmp.getRhs();
        } else if (exitCmp.getRhs() instanceof BinaryInst rb && rb.getParent() == loopBB
                && rb.getOp() == Op.ADD && rb.getRhs() instanceof ConstInt
                && rb.getLhs() instanceof PhiInst rp && rp.getParent() == loopBB
                && rp.getIncomingValueForBlock(loopBB) == rb) {
            ivNext = rb;
            bound = exitCmp.getLhs();
            pred = pred.swap();
        }
        if (ivNext == null) return false;

        PhiInst ivPhi = (PhiInst) ivNext.getLhs();
        int step = ((ConstInt) ivNext.getRhs()).getI32();
        if (step == 0) return false;
        if (bound instanceof Instruction bInst && bInst.getParent() == loopBB) return false;
        Value init = ivPhi.getIncomingValueForBlock(preheader);
        if (init == null) return false;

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

        // 1. 尝试完全展开（常量边界与常量步长）
        if (init instanceof ConstInt initC && bound instanceof ConstInt boundC) {
            int trips = simulateTripCount(initC.getI32(), step, boundC.getI32(), pred, MAX_FULL_TRIPS);
            if (trips >= 1 && trips <= MAX_FULL_TRIPS && trips * bodyInsts.size() <= MAX_FULL_INSTS) {
                performFullUnroll(fn, loopBB, preheader, exitBB, loopPhis, bodyInsts, trips);
                return true;
            }
        }

        // 主循环不复制原比较；若其结果还参与其他计算，则保留原循环。
        if (step != 1 || useMap.get(exitCmp).size() != 1) return false;
        boolean isSle = (pred == Pred.SLE);
        if (pred != Pred.SLT && !isSle) return false;
        if (isSle && bound instanceof ConstInt c && c.getI32() == Integer.MAX_VALUE) return false;
        for (PhiInst ep : exitBB.getPhis()) {
            Value v = ep.getIncomingValueForBlock(loopBB);
            if (v instanceof PhiInst vp && loopPhiSet.contains(vp)) {
                return false;
            }
        }

        Map<PhiInst, ReductionPhi> reductions = findIndependentReductions(loopBB, exitBB, loopPhis, ivPhi, useMap);
        LoopVectorizer plan = vectorize ? LoopVectorizer.analyze(loopBB, bodyInsts, ivPhi, ivNext, exitCmp,
                reductions, useMap) : null;
        int factor = plan == null ? chooseUnrollFactor(loopPhis, bodyInsts, ivPhi, ivNext, exitCmp, reductions)
                : plan.factor();
        if (factor <= 1) return false;

        performPartialUnroll(fn, loopBB, preheader, exitBB, exitCmp, pred, loopPhis, bodyInsts,
                ivPhi, ivNext, init, bound, isSle, factor, reductions, useMap, plan);
        return true;
    }

    private int chooseUnrollFactor(List<PhiInst> loopPhis, List<Instruction> bodyInsts,
                                   PhiInst ivPhi, BinaryInst ivNext, ICmpInst exitCmp,
                                   Map<PhiInst, ReductionPhi> reductions) {
        int effectiveInsts = 0;
        int memOps = 0;
        boolean hasDiv = false;
        for (Instruction inst : bodyInsts) {
            if (inst == ivNext || inst == exitCmp) continue;
            if (inst instanceof LoadInst || inst instanceof StoreInst) memOps++;
            if (inst instanceof BinaryInst b && b.getOp().mayTrap()) hasDiv = true;
            effectiveInsts++;
        }

        int liveCarried = loopPhis.size();
        if (liveCarried > 8) return 1;

        boolean hasDependentCarried = false;
        for (PhiInst p : loopPhis) {
            if (p != ivPhi && !reductions.containsKey(p)) {
                hasDependentCarried = true;
                break;
            }
        }

        if (hasDiv) {
            if (effectiveInsts * 4 <= 36 && liveCarried <= 4) return 4;
            if (effectiveInsts * 2 <= 40) return 2;
            return 1;
        }

        if (effectiveInsts <= 5 && memOps <= 2 && liveCarried <= 4 && !hasDependentCarried) {
            return 8;
        }
        if (effectiveInsts * 4 <= MAX_UNROLLED_MAIN_INSTS && liveCarried <= 6) {
            return 4;
        }
        if (effectiveInsts * 2 <= MAX_UNROLLED_MAIN_INSTS) {
            return 2;
        }
        return 1;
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

    record ReductionPhi(PhiInst phi, BinaryInst updateBin, Value termExpr, Op op, BinaryInst scale) {}

    private static Map<PhiInst, ReductionPhi> findIndependentReductions(
            BasicBlock loopBB, BasicBlock exitBB, List<PhiInst> loopPhis,
            PhiInst ivPhi, Map<Value, Set<Instruction>> useMap) {
        Map<PhiInst, ReductionPhi> reductions = new HashMap<>();
        for (PhiInst phi : loopPhis) {
            if (phi == ivPhi || phi.getType() != IntType.I32) continue;
            Value back = phi.getIncomingValueForBlock(loopBB);
            if (!(back instanceof BinaryInst bin) || bin.getParent() != loopBB) continue;
            if (bin.getOp() != Op.ADD && bin.getOp() != Op.SUB && bin.getOp() != Op.MUL) continue;
            if (useMap.get(bin).stream().anyMatch(u -> u != phi
                    && !(u instanceof PhiInst && u.getParent() == exitBB))) continue;
            Set<Instruction> users = useMap.getOrDefault(phi, Set.of());
            if (users.size() != 1) continue;
            Instruction user = users.iterator().next();
            BinaryInst scale = null;
            if (user != bin) {
                // s' = c*s +/- term，乘积和中间 s 均不能有其他使用者。
                if (bin.getOp() == Op.MUL || !(user instanceof BinaryInst mul) || mul.getParent() != loopBB
                        || mul.getOp() != Op.MUL || mul.getLhs() != phi || !(mul.getRhs() instanceof ConstInt)
                        || useMap.get(mul).size() != 1 || !useMap.get(mul).contains(bin)) continue;
                scale = mul;
            }
            Value acc = scale == null ? phi : scale;
            Value term;
            if (bin.getLhs() == acc) term = bin.getRhs();
            else if (bin.getOp().isCommutative() && bin.getRhs() == acc) term = bin.getLhs();
            else continue;
            if (term == acc) continue;
            reductions.put(phi, new ReductionPhi(phi, bin, term, bin.getOp(), scale));
        }
        return reductions;
    }

    private void performPartialUnroll(Function fn, BasicBlock loopBB, BasicBlock preheader, BasicBlock exitBB,
                                      ICmpInst origExitCmp, Pred normPred, List<PhiInst> loopPhis,
                                      List<Instruction> bodyInsts, PhiInst ivPhi, BinaryInst ivNext,
                                      Value init, Value bound, boolean isSle, int factor,
                                      Map<PhiInst, ReductionPhi> reductions, Map<Value, Set<Instruction>> useMap,
                                      LoopVectorizer plan) {
        BasicBlock unrollPre = new BasicBlock("unroll.pre");
        BasicBlock mainLoop = new BasicBlock("unroll.main");
        BasicBlock dispatchBB = new BasicBlock("unroll.disp");

        fn.insertBlockBefore(loopBB, unrollPre);
        fn.insertBlockAfter(unrollPre, mainLoop);
        fn.insertBlockAfter(mainLoop, dispatchBB);

        preheader.replaceSuccessor(loopBB, unrollPre);

        // 1. unroll.pre：用 i64 计算 diff = effBound - init，判断 diff >= factor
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
        BinaryInst mainTrips64 = new BinaryInst(Op.AND, IntType.I64, diff64, ConstInt.i64(-(long) factor));
        BinaryInst mainEnd64 = new BinaryInst(Op.ADD, IntType.I64, init64, mainTrips64);
        CastInst mainEnd = new CastInst(CastInst.Op.TRUNC, IntType.I32, mainEnd64);
        ICmpInst hasMain = new ICmpInst(Pred.SGE, diff64, ConstInt.i64(factor));
        unrollPre.addInst(diff64);
        unrollPre.addInst(mainTrips64);
        unrollPre.addInst(mainEnd64);
        unrollPre.addInst(mainEnd);
        unrollPre.addInst(hasMain);
        Value enter = hasMain;
        if (isSle && !(bound instanceof ConstInt)) {
            // i <= INT_MAX 的回边可能回绕，保留原循环的终止行为。
            ICmpInst safe = new ICmpInst(Pred.NE, bound, ConstInt.i32(Integer.MAX_VALUE));
            unrollPre.addInst(safe);
            BinaryInst guarded = new BinaryInst(Op.AND, IntType.I1, hasMain, safe);
            unrollPre.addInst(guarded);
            enter = guarded;
        }
        if (plan != null) enter = plan.guardIndices(unrollPre, enter, init, mainEnd);
        unrollPre.addInst(new CondBrInst(enter, mainLoop, loopBB));

        Map<PhiInst, Value> mainBackEdgeVal = new HashMap<>();
        Map<Value, Value> lastIterMap = new HashMap<>();
        if (plan != null) {
            plan.emit(preheader, unrollPre, mainLoop, dispatchBB, mainBackEdgeVal, lastIterMap);
        } else {
            emitScalarMain(loopBB, preheader, unrollPre, mainLoop, origExitCmp, loopPhis, bodyInsts,
                    ivPhi, ivNext, factor, reductions, useMap, mainBackEdgeVal, lastIterMap);
        }
        Value mainIvNext = mainBackEdgeVal.get(ivPhi);
        ICmpInst mainCont = new ICmpInst(Pred.SLT, mainIvNext, mainEnd);
        mainLoop.addInst(mainCont);
        mainLoop.addInst(new CondBrInst(mainCont, mainLoop, dispatchBB));

        // 两种主循环均在 dispatchBB 产生标量结果，直接退出或交给原循环处理尾部。
        ICmpInst needEpilogue = new ICmpInst(normPred, mainIvNext, bound);
        dispatchBB.addInst(needEpilogue);
        dispatchBB.addInst(new CondBrInst(needEpilogue, loopBB, exitBB));
        for (PhiInst origPhi : loopPhis) {
            Value initVal = origPhi.getIncomingValueForBlock(preheader);
            origPhi.removeIncoming(preheader);
            origPhi.addIncoming(unrollPre, initVal);
            origPhi.addIncoming(dispatchBB, mainBackEdgeVal.get(origPhi));
        }
        for (PhiInst exitPhi : exitBB.getPhis()) {
            Value fromLoop = exitPhi.getIncomingValueForBlock(loopBB);
            if (fromLoop != null) {
                Value afterMainVal = resolveAfterMain(fromLoop, ivNext, mainIvNext, mainBackEdgeVal, reductions, lastIterMap);
                exitPhi.addIncoming(dispatchBB, afterMainVal);
            }
        }
    }

    private void emitScalarMain(BasicBlock loopBB, BasicBlock preheader, BasicBlock unrollPre,
                                BasicBlock mainLoop, ICmpInst origExitCmp, List<PhiInst> loopPhis,
                                List<Instruction> bodyInsts, PhiInst ivPhi, BinaryInst ivNext, int factor,
                                Map<PhiInst, ReductionPhi> reductions, Map<Value, Set<Instruction>> useMap,
                                Map<PhiInst, Value> mainBackEdgeVal, Map<Value, Value> lastIterMap) {
        Map<PhiInst, PhiInst> mainPhis = new HashMap<>();
        for (PhiInst origPhi : loopPhis) {
            PhiInst mp = new PhiInst(origPhi.getType());
            mp.addIncoming(unrollPre, origPhi.getIncomingValueForBlock(preheader));
            mainLoop.addInst(mp);
            mainPhis.put(origPhi, mp);
        }

        PhiInst mainIvPhi = mainPhis.get(ivPhi);
        Set<Instruction> skipInBody = new HashSet<>();
        skipInBody.add(ivNext);
        skipInBody.add(origExitCmp);
        for (ReductionPhi rp : reductions.values()) {
            skipInBody.add(rp.updateBin());
            if (rp.scale() != null) skipInBody.add(rp.scale());
        }

        Map<ReductionPhi, List<Value>> reductionTerms = new HashMap<>();
        for (ReductionPhi rp : reductions.values()) {
            reductionTerms.put(rp, new ArrayList<>(factor));
        }

        boolean ivNextUsedInBody = false;
        for (Instruction u : useMap.getOrDefault(ivNext, Set.of())) {
            if (u.getParent() == loopBB && u != origExitCmp) {
                ivNextUsedInBody = true;
                break;
            }
        }

        Value[] ivSteps = new Value[factor + 1];
        ivSteps[0] = mainIvPhi;

        Map<PhiInst, Value> currentPhiVals = new HashMap<>();
        for (PhiInst origPhi : loopPhis) {
            currentPhiVals.put(origPhi, mainPhis.get(origPhi));
        }

        for (int k = 0; k < factor; k++) {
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

            Map<PhiInst, Value> nextPhiVals = new HashMap<>();
            for (PhiInst origPhi : loopPhis) {
                if (origPhi == ivPhi || reductions.containsKey(origPhi)) continue;
                Value origBack = origPhi.getIncomingValueForBlock(loopBB);
                nextPhiVals.put(origPhi, iterMap.getOrDefault(origBack, origBack));
            }
            for (Map.Entry<PhiInst, Value> e : nextPhiVals.entrySet()) {
                currentPhiVals.put(e.getKey(), e.getValue());
            }
            if (k == factor - 1) {
                lastIterMap.putAll(iterMap);
            }
        }

        // 在 F 倍循环末尾按平衡二叉树合并归约项并更新主归纳变量 +F
        for (ReductionPhi rp : reductions.values()) {
            List<Value> terms = reductionTerms.get(rp);
            Value acc = mainPhis.get(rp.phi());
            if (rp.scale() != null) {
                // 展开 F 次后 s' = c^F*s +/- sum(c^(F-1-j)*term[j])，所有乘法按 i32 回绕。
                int c = ((ConstInt) rp.scale().getRhs()).getI32();
                int weight = c;
                for (int j = factor - 2; j >= 0; j--) {
                    BinaryInst weighted = new BinaryInst(Op.MUL, IntType.I32, terms.get(j), ConstInt.i32(weight));
                    mainLoop.addInst(weighted);
                    terms.set(j, weighted);
                    weight *= c;
                }
                BinaryInst scaled = new BinaryInst(Op.MUL, IntType.I32, acc, ConstInt.i32(weight));
                mainLoop.addInst(scaled);
                acc = scaled;
            }
            Op combine = rp.op() == Op.SUB ? Op.ADD : rp.op();
            Value combined = buildBalancedReduction(mainLoop, combine, terms, 0, terms.size());
            BinaryInst accNext = new BinaryInst(rp.op(), IntType.I32, acc, combined);
            mainLoop.addInst(accNext);
            mainBackEdgeVal.put(rp.phi(), accNext);
        }

        Value mainIvNext = ivSteps[factor];
        if (mainIvNext == null) {
            mainIvNext = new BinaryInst(Op.ADD, IntType.I32, mainIvPhi, ConstInt.i32(factor));
            mainLoop.addInst((Instruction) mainIvNext);
            ivSteps[factor] = mainIvNext;
        }
        mainBackEdgeVal.put(ivPhi, mainIvNext);

        for (PhiInst origPhi : loopPhis) {
            if (origPhi != ivPhi && !reductions.containsKey(origPhi)) {
                mainBackEdgeVal.put(origPhi, currentPhiVals.get(origPhi));
            }
            mainPhis.get(origPhi).addIncoming(mainLoop, mainBackEdgeVal.get(origPhi));
        }

    }

    private static Value buildBalancedReduction(BasicBlock bb, Op op, List<Value> terms, int lo, int hi) {
        int len = hi - lo;
        if (len == 1) return terms.get(lo);
        int mid = lo + len / 2;
        Value left = buildBalancedReduction(bb, op, terms, lo, mid);
        Value right = buildBalancedReduction(bb, op, terms, mid, hi);
        BinaryInst node = new BinaryInst(op, IntType.I32, left, right);
        bb.addInst(node);
        return node;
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
