package impl.opt;

import impl.analysis.LoopInfo;
import impl.analysis.LoopInfo.Loop;
import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Constant.Param;
import impl.ir.Constant.ZeroInit;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.AllocaInst;
import impl.ir.Instruction.BrInst;
import impl.ir.Instruction.CallInst;
import impl.ir.Instruction.PhiInst;
import impl.ir.Instruction.RetInst;
import impl.ir.Module;
import impl.ir.Type.VoidType;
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
 * 函数内联与死函数消除 Pass（LoopInfo-Guided Function Inlining & Dead Function Elimination）。
 *
 * 1. 优化动机：消除跨函数调用栈帧、参数传递和返回值传递开销，同时为内联后的调用者解锁跨函数
 *    SROA、常量折叠、魔数除法与循环优化（在热循环内调用小函数或带常量参数调用时收益尤为显著）。
 * 2. 核心算法：
 *    - 借助真实 LoopInfo 计算每个基本块的实际嵌套深度（涵盖循环体内任意分支块，而非仅 header/latch）；
 *    - 多轮按优先级（单调用点 > 深层热循环 > 含常量实参 > 最小 callee 体积）选取最优非递归调用点内联，
 *      直到所有可内联调用点消耗完毕或触及 caller/module 指令预算（修复旧版跨 caller 提前终止与 5 轮限制）；
 *    - 随后从 @main0 出发沿调用图 BFS 删除不可达的 internal 函数。
 * 3. 正确性边界：禁止直接递归与互递归无限展开；被调函数的所有 alloca 提升至调用者 entry 块顶部，
 *    初始化赋值保留在克隆的被调入口块以保证循环内反复调用语义；两趟克隆正确处理循环回边 Phi。
 * 4. 示例：热循环内 if 分支里的小辅助函数或带常量参数调用 -> 准确识别循环深度并内联展开。
 */
public final class InlinePass implements IRPass {
    private static final int SMALL_CALLEE_INSTS = 45;
    private static final int LOOP_CALLEE_INSTS = 140;
    private static final int CONST_ARG_BONUS_INSTS = 35;
    private static final int SINGLE_SITE_INSTS = 350;
    private static final int MAX_CALLER_INSTS = 1500;
    private static final int MAX_MODULE_INSTS = 12000;
    private static final int MAX_INLINE_ROUNDS = 40;

    private record Candidate(Function caller, CallInst call, int score) {}

    @Override
    public String name() {
        return "Inline";
    }

    @Override
    public boolean run(Module module) {
        boolean anyChanged = false;
        for (int round = 0; round < MAX_INLINE_ROUNDS; round++) {
            Map<Function, Integer> callCounts = countCallSites(module);
            Map<Function, Set<Function>> reaches = computeCallReachability(module);

            Candidate best = null;
            for (Function caller : module.getFunctions()) {
                if (caller.isDeclaration()) continue;
                Map<BasicBlock, Integer> loopDepths = computeLoopDepths(caller);

                for (BasicBlock bb : caller.getBlocks()) {
                    int depth = loopDepths.getOrDefault(bb, 0);
                    for (Instruction inst : bb.getInstructions()) {
                        if (!(inst instanceof CallInst call)) continue;
                        Function callee = call.getCallee();
                        int score = inlineScore(caller, callee, call, depth, callCounts, reaches, module);
                        if (score > 0 && (best == null || score > best.score())) {
                            best = new Candidate(caller, call, score);
                        }
                    }
                }
            }

            if (best == null) break;
            inlineCallSite(best.caller(), best.call());
            anyChanged = true;
        }

        anyChanged |= eliminateDeadFunctions(module);
        return anyChanged;
    }

    private int inlineScore(Function caller, Function callee, CallInst call, int loopDepth,
                            Map<Function, Integer> callCounts, Map<Function, Set<Function>> reaches,
                            Module module) {
        if (callee.isDeclaration() || callee == caller) return -1;
        if (reaches.getOrDefault(callee, Set.of()).contains(caller)) return -1;

        int calleeSize = callee.instructionCount();
        int callerSize = caller.instructionCount();
        if (callerSize + calleeSize > MAX_CALLER_INSTS) return -1;
        if (module.totalInstructionCount() + calleeSize > MAX_MODULE_INSTS) return -1;

        int constArgs = 0;
        for (Value arg : call.getOperands()) {
            if (arg instanceof ConstInt) constArgs++;
        }
        int sites = callCounts.getOrDefault(callee, 0);

        boolean eligible = false;
        if (sites == 1 && calleeSize <= SINGLE_SITE_INSTS) {
            eligible = true;
        } else if (calleeSize <= SMALL_CALLEE_INSTS + constArgs * 15) {
            eligible = true;
        } else if (loopDepth > 0 && calleeSize <= LOOP_CALLEE_INSTS + (constArgs > 0 ? CONST_ARG_BONUS_INSTS : 0)) {
            eligible = true;
        }
        if (!eligible) return -1;

        int score = 1000 - Math.min(calleeSize, 500);
        if (sites == 1) score += 800;
        score += loopDepth * 400;
        score += constArgs * 100;
        return score;
    }

    private void inlineCallSite(Function caller, CallInst call) {
        Function callee = call.getCallee();
        BasicBlock callBlock = call.getParent();
        BasicBlock callerEntry = caller.entryBlock();

        BasicBlock afterBlock = new BasicBlock("inline.ret");
        caller.insertBlockAfter(callBlock, afterBlock);

        List<Instruction> origInsts = new ArrayList<>(callBlock.getInstructions());
        int callIdx = origInsts.indexOf(call);
        for (int i = callIdx + 1; i < origInsts.size(); i++) {
            Instruction tailInst = origInsts.get(i);
            callBlock.removeInst(tailInst);
            afterBlock.addInst(tailInst);
        }
        for (BasicBlock succ : afterBlock.getSuccessors()) {
            for (PhiInst phi : succ.getPhis()) {
                phi.replaceIncomingBlock(callBlock, afterBlock);
            }
        }

        Map<Value, Value> valMap = new HashMap<>();
        List<Param> formals = callee.getParams();
        for (int i = 0; i < formals.size(); i++) {
            valMap.put(formals.get(i), call.getArg(i));
        }

        Map<BasicBlock, BasicBlock> blockMap = new HashMap<>();
        BasicBlock insertAnchor = callBlock;
        for (BasicBlock origBB : callee.getBlocks()) {
            BasicBlock clonedBB = new BasicBlock("inl." + callee.getName() + "." + origBB.getName());
            caller.insertBlockAfter(insertAnchor, clonedBB);
            insertAnchor = clonedBB;
            blockMap.put(origBB, clonedBB);
        }

        List<Instruction[]> origToClonePairs = new ArrayList<>();
        List<BasicBlock> retBlocks = new ArrayList<>();
        List<Value> origRetVals = new ArrayList<>();

        for (BasicBlock origBB : callee.getBlocks()) {
            BasicBlock clonedBB = blockMap.get(origBB);
            for (Instruction origInst : origBB.getInstructions()) {
                if (origInst instanceof AllocaInst alloca) {
                    AllocaInst hoisted = new AllocaInst(alloca.getAllocatedType());
                    callerEntry.addFirst(hoisted);
                    valMap.put(alloca, hoisted);
                } else if (origInst instanceof RetInst ret) {
                    retBlocks.add(clonedBB);
                    origRetVals.add(ret.getReturnValue());
                    clonedBB.addInst(new BrInst(afterBlock));
                } else {
                    Instruction clonedInst = origInst.cloneWithRemap(valMap, blockMap);
                    clonedBB.addInst(clonedInst);
                    valMap.put(origInst, clonedInst);
                    origToClonePairs.add(new Instruction[] { origInst, clonedInst });
                }
            }
        }

        for (Instruction[] pair : origToClonePairs) {
            Instruction orig = pair[0];
            Instruction cloned = pair[1];
            for (int i = 0; i < orig.getNumOperands(); i++) {
                Value origOp = orig.getOperand(i);
                cloned.setOperand(i, valMap.getOrDefault(origOp, origOp));
            }
            if (cloned instanceof PhiInst clonedPhi && orig instanceof PhiInst origPhi) {
                for (int i = 0; i < origPhi.getNumIncoming(); i++) {
                    BasicBlock origIn = origPhi.getIncomingBlock(i);
                    BasicBlock mappedIn = blockMap.getOrDefault(origIn, origIn);
                    Value origVal = origPhi.getIncomingValue(i);
                    Value mappedVal = valMap.getOrDefault(origVal, origVal);
                    clonedPhi.setOperand(i, mappedVal);
                    if (clonedPhi.getIncomingBlock(i) != mappedIn) {
                        clonedPhi.replaceIncomingBlock(clonedPhi.getIncomingBlock(i), mappedIn);
                    }
                }
            }
        }

        BasicBlock clonedEntry = blockMap.get(callee.entryBlock());
        call.removeFromParent();
        callBlock.addInst(new BrInst(clonedEntry));

        if (call.getType() != VoidType.VOID) {
            if (retBlocks.isEmpty()) {
                caller.replaceAllUsesWith(call, ZeroInit.of(call.getType()));
            } else if (retBlocks.size() == 1) {
                Value rv = origRetVals.get(0);
                Value mappedRv = valMap.getOrDefault(rv, rv);
                caller.replaceAllUsesWith(call, mappedRv);
            } else {
                PhiInst retPhi = new PhiInst(call.getType());
                for (int i = 0; i < retBlocks.size(); i++) {
                    Value rv = origRetVals.get(i);
                    retPhi.addIncoming(retBlocks.get(i), valMap.getOrDefault(rv, rv));
                }
                afterBlock.addFirst(retPhi);
                caller.replaceAllUsesWith(call, retPhi);
            }
        }
    }

    private static Map<Function, Integer> countCallSites(Module module) {
        Map<Function, Integer> counts = new HashMap<>();
        for (Function fn : module.getFunctions()) {
            if (fn.isDeclaration()) continue;
            for (BasicBlock bb : fn.getBlocks()) {
                for (Instruction inst : bb.getInstructions()) {
                    if (inst instanceof CallInst call) {
                        counts.merge(call.getCallee(), 1, Integer::sum);
                    }
                }
            }
        }
        return counts;
    }

    private static Map<Function, Set<Function>> computeCallReachability(Module module) {
        Map<Function, Set<Function>> direct = new HashMap<>();
        for (Function fn : module.getFunctions()) {
            Set<Function> callees = new HashSet<>();
            direct.put(fn, callees);
            if (fn.isDeclaration()) continue;
            for (BasicBlock bb : fn.getBlocks()) {
                for (Instruction inst : bb.getInstructions()) {
                    if (inst instanceof CallInst call) {
                        callees.add(call.getCallee());
                    }
                }
            }
        }
        Map<Function, Set<Function>> reaches = new HashMap<>();
        for (Function fn : module.getFunctions()) {
            Set<Function> seen = new HashSet<>();
            Queue<Function> q = new ArrayDeque<>(direct.getOrDefault(fn, Set.of()));
            while (!q.isEmpty()) {
                Function cur = q.poll();
                if (seen.add(cur)) {
                    q.addAll(direct.getOrDefault(cur, Set.of()));
                }
            }
            reaches.put(fn, seen);
        }
        return reaches;
    }

    private static Map<BasicBlock, Integer> computeLoopDepths(Function fn) {
        Map<BasicBlock, Integer> depths = new HashMap<>();
        LoopInfo info = new LoopInfo(fn);
        for (Loop loop : info.getLoopsInnermostFirst()) {
            int d = loop.getDepth();
            for (BasicBlock bb : loop.getBody()) {
                depths.merge(bb, d, Math::max);
            }
        }
        return depths;
    }

    public static boolean eliminateDeadFunctions(Module module) {
        Set<Function> reachable = new HashSet<>();
        Queue<Function> q = new ArrayDeque<>();
        for (Function fn : module.getFunctions()) {
            if (!fn.isDeclaration() && fn.isExternal()) {
                reachable.add(fn);
                q.add(fn);
            }
        }
        while (!q.isEmpty()) {
            Function fn = q.poll();
            for (BasicBlock bb : fn.getBlocks()) {
                for (Instruction inst : bb.getInstructions()) {
                    if (inst instanceof CallInst call) {
                        Function callee = call.getCallee();
                        if (!callee.isDeclaration() && reachable.add(callee)) {
                            q.add(callee);
                        }
                    }
                }
            }
        }
        boolean changed = false;
        for (Function fn : new ArrayList<>(module.getFunctions())) {
            if (!fn.isDeclaration() && !reachable.contains(fn)) {
                module.removeFunction(fn);
                changed = true;
            }
        }
        return changed;
    }
}
