package impl.analysis;

import impl.ir.BasicBlock;
import impl.ir.Function;
import impl.ir.Instruction.BrInst;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Queue;
import java.util.Set;

/**
 * 自然循环分析（Natural Loop Detection & Nesting Tree）。
 *
 * 基于 DominatorTree 识别回边 (latch -> header，其中 header 支配 latch)，
 * 按同一 header 合并自然循环体并构建嵌套层次树，按由内向外顺序输出以服务 LICM、循环旋转与展开。
 */
public final class LoopInfo {

    public static final class Loop {
        private final BasicBlock header;
        private final Set<BasicBlock> body = new LinkedHashSet<>();
        private final List<BasicBlock> latches = new ArrayList<>();
        private Loop parent;
        private final List<Loop> children = new ArrayList<>();
        private int depth = 1;

        public Loop(BasicBlock header) {
            this.header = header;
            this.body.add(header);
        }

        public BasicBlock getHeader() {
            return header;
        }

        public Set<BasicBlock> getBody() {
            return body;
        }

        public List<BasicBlock> getLatches() {
            return latches;
        }

        public Loop getParent() {
            return parent;
        }

        public List<Loop> getChildren() {
            return children;
        }

        public int getDepth() {
            return depth;
        }

        public boolean isInnermost() {
            return children.isEmpty();
        }

        public List<BasicBlock> getExitBlocks() {
            Set<BasicBlock> exits = new LinkedHashSet<>();
            for (BasicBlock bb : body) {
                for (BasicBlock succ : bb.getSuccessors()) {
                    if (!body.contains(succ)) {
                        exits.add(succ);
                    }
                }
            }
            return new ArrayList<>(exits);
        }

        public List<BasicBlock> getExitingBlocks() {
            List<BasicBlock> exiting = new ArrayList<>();
            for (BasicBlock bb : body) {
                for (BasicBlock succ : bb.getSuccessors()) {
                    if (!body.contains(succ)) {
                        exiting.add(bb);
                        break;
                    }
                }
            }
            return exiting;
        }

        public BasicBlock getPreheader(Map<BasicBlock, List<BasicBlock>> preds) {
            BasicBlock pre = null;
            for (BasicBlock p : preds.getOrDefault(header, List.of())) {
                if (!body.contains(p)) {
                    if (pre != null) return null;
                    pre = p;
                }
            }
            if (pre == null) return null;
            return (pre.getTerminator() instanceof BrInst) ? pre : null;
        }
    }

    private final List<Loop> loopsInnermostFirst = new ArrayList<>();
    private final Map<BasicBlock, Loop> headerToLoop = new LinkedHashMap<>();

    public LoopInfo(Function fn) {
        if (fn.isDeclaration() || fn.entryBlock() == null) return;
        DominatorTree dom = new DominatorTree(fn);
        Map<BasicBlock, List<BasicBlock>> preds = fn.computePredecessors();

        // 1. 通过回边 (latch -> header, header dom latch) 构造自然循环
        for (BasicBlock latch : dom.getRpo()) {
            for (BasicBlock succ : latch.getSuccessors()) {
                if (dom.dominates(succ, latch)) {
                    Loop loop = headerToLoop.computeIfAbsent(succ, Loop::new);
                    if (!loop.latches.contains(latch)) {
                        loop.latches.add(latch);
                    }
                    collectNaturalBody(loop, latch, preds, dom);
                }
            }
        }

        // 2. 按循环体规模升序排列（内层在前）并建立嵌套关系
        loopsInnermostFirst.addAll(headerToLoop.values());
        loopsInnermostFirst.sort(Comparator.comparingInt(l -> l.body.size()));

        for (int i = 0; i < loopsInnermostFirst.size(); i++) {
            Loop inner = loopsInnermostFirst.get(i);
            for (int j = i + 1; j < loopsInnermostFirst.size(); j++) {
                Loop outer = loopsInnermostFirst.get(j);
                if (outer.body.contains(inner.header)) {
                    inner.parent = outer;
                    outer.children.add(inner);
                    break;
                }
            }
        }

        // 3. 自顶向下计算嵌套深度
        for (int i = loopsInnermostFirst.size() - 1; i >= 0; i--) {
            Loop l = loopsInnermostFirst.get(i);
            l.depth = (l.parent == null) ? 1 : l.parent.depth + 1;
        }
    }

    private static void collectNaturalBody(Loop loop, BasicBlock latch,
                                           Map<BasicBlock, List<BasicBlock>> preds,
                                           DominatorTree dom) {
        if (loop.body.add(latch)) {
            Queue<BasicBlock> q = new ArrayDeque<>();
            q.add(latch);
            while (!q.isEmpty()) {
                BasicBlock cur = q.poll();
                for (BasicBlock p : preds.getOrDefault(cur, List.of())) {
                    if (dom.isReachable(p) && dom.dominates(loop.header, p) && loop.body.add(p)) {
                        q.add(p);
                    }
                }
            }
        }
    }

    public List<Loop> getLoopsInnermostFirst() {
        return Collections.unmodifiableList(loopsInnermostFirst);
    }

    public Loop getLoopForHeader(BasicBlock header) {
        return headerToLoop.get(header);
    }
}
