package impl.opt;

import impl.analysis.DominatorTree;
import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.AllocaInst;
import impl.ir.Instruction.LoadInst;
import impl.ir.Instruction.PhiInst;
import impl.ir.Instruction.StoreInst;
import impl.ir.Module;
import impl.ir.Type.IntType;
import impl.ir.Value;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Queue;
import java.util.Set;

/**
 * 标准 SSA 构造 Pass（Promote Memory to Register / Mem2Reg）。
 *
 * 1. 优化动机：将 entry 块中的局部标量 i32 alloca 栈槽提升为纯 SSA 虚拟寄存器，
 *    消除高频内存 load/store，并为后续 SCCP、GVN、LICM 与循环展开提供 SSA 载体。
 * 2. 核心算法：对每个可提升的标量 alloca 计算定义块的迭代支配边界 (IDF) 插入 Phi 节点，
 *    随后沿支配树 DFS 遍历执行变量重命名（单块/无读特例直接就地消除）。
 * 3. 正确性边界：仅提升从未逃逸的 entry 标量 i32 alloca（所有使用仅限于 load 与 store 的目标指针）；
 *    单块快速路径仅在块为 entry 或首次访问即写覆盖 (Store) 时启用，避免循环体内先读后写丢失跨迭代值。
 * 4. 示例：alloca i32 + store 0 + 循环内 load/add/store -> 消除全部栈访存，转为循环头 phi i32。
 */
public final class Mem2RegPass implements IRPass {

    @Override
    public String name() {
        return "Mem2Reg";
    }

    @Override
    public boolean run(Module module) {
        boolean anyChanged = false;
        CFGSimplifyPass cfgCleanup = new CFGSimplifyPass();
        for (Function fn : module.getFunctions()) {
            if (!fn.isDeclaration()) {
                anyChanged |= runOnFunction(fn, cfgCleanup);
            }
        }
        return anyChanged;
    }

    public boolean runOnFunction(Function fn, CFGSimplifyPass cfgCleanup) {
        // Mem2Reg 前先清理不可达块与重复边，保证支配边界与 Phi 前驱准确
        boolean changed = cfgCleanup.runOnFunction(fn);
        BasicBlock entry = fn.entryBlock();
        if (entry == null) return changed;

        Map<Value, Set<Instruction>> useMap = fn.buildUseMap();
        List<AllocaInst> promotable = new ArrayList<>();
        for (Instruction inst : entry.getInstructions()) {
            if (inst instanceof AllocaInst alloca && isPromotable(alloca, useMap)) {
                promotable.add(alloca);
            }
        }
        if (promotable.isEmpty()) return changed;

        Set<AllocaInst> multiBlockAllocas = new LinkedHashSet<>();
        Set<Instruction> toRemove = new HashSet<>();

        // 快速路径：无加载或安全单块局部标量
        for (AllocaInst alloca : promotable) {
            Set<Instruction> users = useMap.getOrDefault(alloca, Set.of());
            if (users.isEmpty()) {
                toRemove.add(alloca);
                continue;
            }
            boolean hasLoad = false;
            Set<BasicBlock> userBlocks = new HashSet<>();
            for (Instruction u : users) {
                if (u instanceof LoadInst) hasLoad = true;
                userBlocks.add(u.getParent());
            }
            if (!hasLoad) {
                toRemove.addAll(users);
                toRemove.add(alloca);
                continue;
            }
            if (userBlocks.size() == 1) {
                BasicBlock onlyBlock = userBlocks.iterator().next();
                if (tryPromoteSingleBlock(alloca, onlyBlock, entry, fn, useMap, toRemove)) {
                    continue;
                }
            }
            multiBlockAllocas.add(alloca);
        }

        for (Instruction dead : toRemove) {
            dead.removeFromParent();
            changed = true;
        }
        toRemove.clear();

        if (multiBlockAllocas.isEmpty()) {
            return changed;
        }

        DominatorTree domTree = new DominatorTree(fn);
        Map<PhiInst, AllocaInst> phiToAlloca = new HashMap<>();
        Map<BasicBlock, List<PhiInst>> insertedPhis = new HashMap<>();

        // 1. 计算 IDF 并插入空 Phi 节点
        for (AllocaInst alloca : multiBlockAllocas) {
            Set<BasicBlock> defBlocks = new LinkedHashSet<>();
            for (Instruction u : useMap.getOrDefault(alloca, Set.of())) {
                if (u instanceof StoreInst) {
                    defBlocks.add(u.getParent());
                }
            }
            Set<BasicBlock> phiBlocks = new LinkedHashSet<>();
            Queue<BasicBlock> worklist = new ArrayDeque<>(defBlocks);
            while (!worklist.isEmpty()) {
                BasicBlock defB = worklist.poll();
                for (BasicBlock df : domTree.getFrontier(defB)) {
                    if (phiBlocks.add(df)) {
                        PhiInst phi = new PhiInst(IntType.I32);
                        df.addFirst(phi);
                        phiToAlloca.put(phi, alloca);
                        insertedPhis.computeIfAbsent(df, k -> new ArrayList<>()).add(phi);
                        if (!defBlocks.contains(df)) {
                            worklist.add(df);
                        }
                    }
                }
            }
        }

        // 2. 沿支配树 DFS 执行 SSA 重命名
        Map<AllocaInst, Deque<Value>> stacks = new HashMap<>();
        for (AllocaInst alloca : multiBlockAllocas) {
            Deque<Value> stack = new ArrayDeque<>();
            stack.push(ConstInt.i32(0));
            stacks.put(alloca, stack);
        }

        renameBlock(entry, domTree, multiBlockAllocas, phiToAlloca, insertedPhis, stacks, fn, useMap, toRemove);

        for (Instruction dead : toRemove) {
            dead.removeFromParent();
        }
        for (AllocaInst alloca : multiBlockAllocas) {
            alloca.removeFromParent();
        }

        // 3. 清理仅单一到达值或自引用的冗余 Phi
        simplifyTrivialPhis(fn);
        return true;
    }

    private boolean isPromotable(AllocaInst alloca, Map<Value, Set<Instruction>> useMap) {
        if (alloca.getAllocatedType() != IntType.I32) {
            return false;
        }
        for (Instruction u : useMap.getOrDefault(alloca, Set.of())) {
            if (u instanceof LoadInst l && l.getPtr() == alloca) {
                continue;
            }
            if (u instanceof StoreInst s && s.getPtr() == alloca && s.getVal() != alloca) {
                continue;
            }
            return false;
        }
        return true;
    }

    private boolean tryPromoteSingleBlock(AllocaInst alloca, BasicBlock bb, BasicBlock entry,
                                          Function fn, Map<Value, Set<Instruction>> useMap,
                                          Set<Instruction> toRemove) {
        // 若块不是 entry，仅当该块内对 alloca 的首次访问就是 StoreInst（写覆盖）时才无循环跨迭代依赖
        if (bb != entry) {
            for (Instruction inst : bb.getInstructions()) {
                if (inst instanceof LoadInst l && l.getPtr() == alloca) {
                    return false;
                }
                if (inst instanceof StoreInst s && s.getPtr() == alloca) {
                    break;
                }
            }
        }
        Value curVal = ConstInt.i32(0);
        for (Instruction inst : bb.getInstructions()) {
            if (inst instanceof LoadInst l && l.getPtr() == alloca) {
                fn.replaceAllUsesWith(l, curVal, useMap);
                toRemove.add(l);
            } else if (inst instanceof StoreInst s && s.getPtr() == alloca) {
                curVal = s.getVal();
                toRemove.add(s);
            }
        }
        toRemove.add(alloca);
        return true;
    }

    private void renameBlock(BasicBlock bb,
                             DominatorTree domTree,
                             Set<AllocaInst> targetAllocas,
                             Map<PhiInst, AllocaInst> phiToAlloca,
                             Map<BasicBlock, List<PhiInst>> insertedPhis,
                             Map<AllocaInst, Deque<Value>> stacks,
                             Function fn,
                             Map<Value, Set<Instruction>> useMap,
                             Set<Instruction> toRemove) {
        Map<AllocaInst, Integer> pushCounts = new HashMap<>();

        for (PhiInst phi : insertedPhis.getOrDefault(bb, List.of())) {
            AllocaInst a = phiToAlloca.get(phi);
            stacks.get(a).push(phi);
            pushCounts.merge(a, 1, Integer::sum);
        }

        for (Instruction inst : bb.getInstructions()) {
            if (inst instanceof LoadInst l && l.getPtr() instanceof AllocaInst a && targetAllocas.contains(a)) {
                Value replacement = stacks.get(a).peek();
                fn.replaceAllUsesWith(l, replacement, useMap);
                toRemove.add(l);
            } else if (inst instanceof StoreInst s && s.getPtr() instanceof AllocaInst a && targetAllocas.contains(a)) {
                stacks.get(a).push(s.getVal());
                pushCounts.merge(a, 1, Integer::sum);
                toRemove.add(s);
            }
        }

        for (BasicBlock succ : bb.getSuccessors()) {
            for (PhiInst phi : insertedPhis.getOrDefault(succ, List.of())) {
                AllocaInst a = phiToAlloca.get(phi);
                phi.addIncoming(bb, stacks.get(a).peek());
            }
        }

        for (BasicBlock child : domTree.getChildren(bb)) {
            renameBlock(child, domTree, targetAllocas, phiToAlloca, insertedPhis, stacks, fn, useMap, toRemove);
        }

        for (Map.Entry<AllocaInst, Integer> e : pushCounts.entrySet()) {
            Deque<Value> st = stacks.get(e.getKey());
            for (int i = 0; i < e.getValue(); i++) {
                st.pop();
            }
        }
    }

    private void simplifyTrivialPhis(Function fn) {
        boolean changed;
        do {
            changed = false;
            for (BasicBlock bb : fn.getBlocks()) {
                for (PhiInst phi : bb.getPhis()) {
                    Value unique = null;
                    boolean trivial = true;
                    for (int i = 0; i < phi.getNumIncoming(); i++) {
                        Value v = phi.getIncomingValue(i);
                        if (v == phi) continue;
                        if (unique == null) {
                            unique = v;
                        } else if (!unique.equals(v)) {
                            trivial = false;
                            break;
                        }
                    }
                    if (trivial) {
                        Value rep = unique != null ? unique : ConstInt.i32(0);
                        fn.replaceAllUsesWith(phi, rep);
                        bb.removeInst(phi);
                        changed = true;
                    }
                }
            }
        } while (changed);
    }
}
