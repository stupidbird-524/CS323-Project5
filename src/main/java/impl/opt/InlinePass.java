package impl.opt;

import impl.analysis.DominatorTree;
import impl.ir.BasicBlock;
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
 * 函数内联与死函数消除 Pass（Function Inlining & Dead Function Elimination）。
 *
 * 1. 优化动机：消除跨函数调用栈帧、参数传递和返回值传递开销，同时为内联后的调用者解锁跨函数
 *    SROA、常量折叠、魔数除法与循环优化（对小工具函数或单调用点函数收益显著）。
 * 2. 核心算法：多轮检查非递归调用点：满足单调用点小中函数（<=350 条指令）、极小函数（<=45 条指令）
 *    或循环内中等函数（<=110 条指令）且未超预算时执行完整 CFG 克隆与 Phi 汇合内联；
 *    随后从 @main0 出发沿调用图 BFS 删除不可达的 internal 函数。
 * 3. 正确性边界：禁止直接递归与互递归无限展开；被调函数的所有 alloca 提升至调用者 entry 块顶部，
 *    初始化赋值保留在克隆的被调入口块以保证循环内反复调用语义；两趟克隆正确处理循环回边 Phi。
 * 4. 示例：循环内调用 add(a[i], b[i]) -> 直接内联为单条 add 指令，零函数调用。
 */
public final class InlinePass implements IRPass {
    private static final int SMALL_CALLEE_INSTS = 45;
    private static final int LOOP_CALLEE_INSTS = 110;
    private static final int SINGLE_SITE_INSTS = 350;
    private static final int MAX_CALLER_INSTS = 1500;
    private static final int MAX_MODULE_INSTS = 12000;

    @Override
    public String name() {
        return "Inline";
    }

    @Override
    public boolean run(Module module) {
        boolean anyChanged = false;
        for (int round = 0; round < 5; round++) {
            boolean roundChanged = false;
            Map<Function, Integer> callCounts = countCallSites(module);
            Map<Function, Set<Function>> reaches = computeCallReachability(module);

            for (Function caller : new ArrayList<>(module.getFunctions())) {
                if (caller.isDeclaration()) continue;
                Set<BasicBlock> loopBlocks = approximateLoopBlocks(caller);

                for (BasicBlock bb : new ArrayList<>(caller.getBlocks())) {
                    for (Instruction inst : new ArrayList<>(bb.getInstructions())) {
                        if (!(inst instanceof CallInst call)) continue;
                        Function callee = call.getCallee();
                        if (!shouldInline(caller, callee, call, bb, loopBlocks, callCounts, reaches, module)) {
                            continue;
                        }
                        inlineCallSite(caller, call);
                        roundChanged = true;
                        anyChanged = true;
                        // 重新计数防止指数级膨胀
                        callCounts = countCallSites(module);
                        break;
                    }
                    if (roundChanged) break;
                }
            }
            if (!roundChanged) break;
        }

        anyChanged |= eliminateDeadFunctions(module);
        return anyChanged;
    }

    private boolean shouldInline(Function caller, Function callee, CallInst call, BasicBlock callBB,
                                 Set<BasicBlock> loopBlocks, Map<Function, Integer> callCounts,
                                 Map<Function, Set<Function>> reaches, Module module) {
        if (callee.isDeclaration() || callee == caller) return false;
        // 禁止互递归环路内联
        if (reaches.getOrDefault(callee, Set.of()).contains(caller)) return false;

        int calleeSize = callee.instructionCount();
        int callerSize = caller.instructionCount();
        if (callerSize + calleeSize > MAX_CALLER_INSTS) return false;
        if (module.totalInstructionCount() + calleeSize > MAX_MODULE_INSTS) return false;

        int sites = callCounts.getOrDefault(callee, 0);
        if (sites == 1 && calleeSize <= SINGLE_SITE_INSTS) return true;
        if (calleeSize <= SMALL_CALLEE_INSTS) return true;
        if (loopBlocks.contains(callBB) && calleeSize <= LOOP_CALLEE_INSTS) return true;
        return false;
    }

    private void inlineCallSite(Function caller, CallInst call) {
        Function callee = call.getCallee();
        BasicBlock callBlock = call.getParent();
        BasicBlock callerEntry = caller.entryBlock();

        // 1. 将 callBlock 从 call 之后拆分为 afterBlock
        BasicBlock afterBlock = new BasicBlock("inline.ret");
        caller.insertBlockAfter(callBlock, afterBlock);

        List<Instruction> origInsts = new ArrayList<>(callBlock.getInstructions());
        int callIdx = origInsts.indexOf(call);
        for (int i = callIdx + 1; i < origInsts.size(); i++) {
            Instruction tailInst = origInsts.get(i);
            callBlock.removeInst(tailInst);
            afterBlock.addInst(tailInst);
        }
        // 更新 afterBlock 后继中的 Phi 来块标记
        for (BasicBlock succ : afterBlock.getSuccessors()) {
            for (PhiInst phi : succ.getPhis()) {
                phi.replaceIncomingBlock(callBlock, afterBlock);
            }
        }

        // 2. 准备值映射与块映射，先复制所有基本块框架
        Map<Value, Value> valMap = new HashMap<>();
        List<Param> formals = callee.getParams();
        for (int i = 0; i < formals.size(); i++) {
            valMap.put(formals.get(i), call.getArg(i));
        }

        Map<BasicBlock, BasicBlock> blockMap = new HashMap<>();
        List<BasicBlock> clonedBlocks = new ArrayList<>();
        BasicBlock insertAnchor = callBlock;
        for (BasicBlock origBB : callee.getBlocks()) {
            BasicBlock clonedBB = new BasicBlock("inl." + callee.getName() + "." + origBB.getName());
            caller.insertBlockAfter(insertAnchor, clonedBB);
            insertAnchor = clonedBB;
            blockMap.put(origBB, clonedBB);
            clonedBlocks.add(clonedBB);
        }

        // 3. 第一趟克隆：先创建所有指令占位并建立 valMap（alloca 提升到 callerEntry）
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

        // 4. 第二趟回填：重映射可能向前引用（循环回边）的操作数和 Phi 来块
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
                    // 重置 Phi 第 i 项（通过直接重写 clonedPhi）
                    clonedPhi.setOperand(i, mappedVal);
                    // cloneWithRemap 时 blockMap 已完整，incomingBlocks 已准确映射
                    if (clonedPhi.getIncomingBlock(i) != mappedIn) {
                        clonedPhi.replaceIncomingBlock(clonedPhi.getIncomingBlock(i), mappedIn);
                    }
                }
            }
        }

        // 5. 连接 callBlock -> clonedEntry，并移除 call，用 Phi 汇合返回值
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

    private static Set<BasicBlock> approximateLoopBlocks(Function fn) {
        DominatorTree dom = new DominatorTree(fn);
        Set<BasicBlock> loopBlocks = new HashSet<>();
        for (BasicBlock bb : fn.getBlocks()) {
            if (!dom.isReachable(bb)) continue;
            for (BasicBlock succ : bb.getSuccessors()) {
                if (dom.dominates(succ, bb)) {
                    loopBlocks.add(bb);
                    loopBlocks.add(succ);
                }
            }
        }
        return loopBlocks;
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
