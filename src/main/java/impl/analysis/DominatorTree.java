package impl.analysis;

import impl.ir.BasicBlock;
import impl.ir.Function;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * 支配树与支配边界计算（Cooper–Harvey–Kennedy 迭代算法）。
 * 同时通过支配树 DFS 区间 (tin, tout) 提供 O(1) 的支配关系查询。
 */
public final class DominatorTree {
    private final List<BasicBlock> rpo = new ArrayList<>();
    private final Map<BasicBlock, Integer> rpoIndex = new HashMap<>();
    private final Map<BasicBlock, BasicBlock> idom = new HashMap<>();
    private final Map<BasicBlock, List<BasicBlock>> children = new HashMap<>();
    private final Map<BasicBlock, Set<BasicBlock>> frontier = new HashMap<>();
    private final Map<BasicBlock, Integer> tin = new HashMap<>();
    private final Map<BasicBlock, Integer> tout = new HashMap<>();
    private int dfsTimer = 0;

    public DominatorTree(Function fn) {
        BasicBlock entry = fn.entryBlock();
        if (entry == null) return;

        // 1. 计算从 entry 可达的逆后序 (RPO)
        List<BasicBlock> postOrder = new ArrayList<>();
        Set<BasicBlock> visited = new HashSet<>();
        dfsPostOrder(entry, visited, postOrder);
        for (int i = postOrder.size() - 1; i >= 0; i--) {
            BasicBlock bb = postOrder.get(i);
            rpoIndex.put(bb, rpo.size());
            rpo.add(bb);
        }

        Map<BasicBlock, List<BasicBlock>> allPreds = fn.computePredecessors();
        Map<BasicBlock, List<BasicBlock>> reachPreds = new HashMap<>();
        for (BasicBlock bb : rpo) {
            List<BasicBlock> rp = new ArrayList<>();
            for (BasicBlock p : allPreds.getOrDefault(bb, List.of())) {
                if (rpoIndex.containsKey(p)) {
                    rp.add(p);
                }
            }
            reachPreds.put(bb, rp);
        }

        // 2. Cooper-Harvey-Kennedy 迭代求直接支配节点 idom
        int n = rpo.size();
        int[] idomIdx = new int[n];
        for (int i = 0; i < n; i++) idomIdx[i] = -1;
        idomIdx[0] = 0;

        boolean changed = true;
        while (changed) {
            changed = false;
            for (int bIdx = 1; bIdx < n; bIdx++) {
                BasicBlock b = rpo.get(bIdx);
                int newIdom = -1;
                for (BasicBlock p : reachPreds.get(b)) {
                    int pIdx = rpoIndex.get(p);
                    if (idomIdx[pIdx] != -1) {
                        if (newIdom == -1) {
                            newIdom = pIdx;
                        } else {
                            newIdom = intersect(pIdx, newIdom, idomIdx);
                        }
                    }
                }
                if (newIdom != -1 && idomIdx[bIdx] != newIdom) {
                    idomIdx[bIdx] = newIdom;
                    changed = true;
                }
            }
        }

        for (int i = 0; i < n; i++) {
            BasicBlock bb = rpo.get(i);
            children.put(bb, new ArrayList<>());
            frontier.put(bb, new LinkedHashSet<>());
            if (i == 0) {
                idom.put(bb, bb);
            } else {
                BasicBlock dom = rpo.get(idomIdx[i]);
                idom.put(bb, dom);
                children.get(dom).add(bb);
            }
        }

        // 3. 预计算支配树 DFS 时间戳以支持 O(1) 支配判定
        dfsDomTree(entry);

        // 4. 计算支配边界 (Dominance Frontier)
        for (BasicBlock b : rpo) {
            List<BasicBlock> preds = reachPreds.get(b);
            if (preds.size() >= 2) {
                BasicBlock stop = idom.get(b);
                for (BasicBlock p : preds) {
                    BasicBlock runner = p;
                    while (runner != stop) {
                        frontier.get(runner).add(b);
                        runner = idom.get(runner);
                    }
                }
            }
        }
    }

    private static void dfsPostOrder(BasicBlock bb, Set<BasicBlock> visited, List<BasicBlock> postOrder) {
        if (!visited.add(bb)) return;
        for (BasicBlock succ : bb.getSuccessors()) {
            dfsPostOrder(succ, visited, postOrder);
        }
        postOrder.add(bb);
    }

    private static int intersect(int b1, int b2, int[] idomIdx) {
        int f1 = b1;
        int f2 = b2;
        while (f1 != f2) {
            while (f1 > f2) {
                f1 = idomIdx[f1];
            }
            while (f2 > f1) {
                f2 = idomIdx[f2];
            }
        }
        return f1;
    }

    private void dfsDomTree(BasicBlock bb) {
        tin.put(bb, dfsTimer++);
        for (BasicBlock child : children.getOrDefault(bb, List.of())) {
            dfsDomTree(child);
        }
        tout.put(bb, dfsTimer++);
    }

    public boolean isReachable(BasicBlock bb) {
        return rpoIndex.containsKey(bb);
    }

    public List<BasicBlock> getRpo() {
        return Collections.unmodifiableList(rpo);
    }

    public BasicBlock getIdom(BasicBlock bb) {
        return idom.get(bb);
    }

    public List<BasicBlock> getChildren(BasicBlock bb) {
        return children.getOrDefault(bb, List.of());
    }

    public Set<BasicBlock> getFrontier(BasicBlock bb) {
        return frontier.getOrDefault(bb, Set.of());
    }

    /** 若块 a 支配块 b（含 a == b），返回 true；不可达块均返回 false。 */
    public boolean dominates(BasicBlock a, BasicBlock b) {
        Integer taIn = tin.get(a);
        Integer tbIn = tin.get(b);
        if (taIn == null || tbIn == null) return false;
        return taIn <= tbIn && tout.get(b) <= tout.get(a);
    }

    /** 支配树前序遍历列表（外层 GVN 等 Pass 直接复用）。 */
    public List<BasicBlock> preorder() {
        List<BasicBlock> result = new ArrayList<>(rpo.size());
        if (!rpo.isEmpty()) {
            collectPreorder(rpo.get(0), result);
        }
        return result;
    }

    private void collectPreorder(BasicBlock bb, List<BasicBlock> out) {
        out.add(bb);
        for (BasicBlock c : getChildren(bb)) {
            collectPreorder(c, out);
        }
    }
}
