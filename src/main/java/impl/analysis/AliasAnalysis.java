package impl.analysis;

import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Constant.GlobalVar;
import impl.ir.Constant.Param;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.AllocaInst;
import impl.ir.Instruction.CallInst;
import impl.ir.Instruction.GetElementPtrInst;
import impl.ir.Instruction.LoadInst;
import impl.ir.Instruction.MemCpyInst;
import impl.ir.Instruction.MemSetInst;
import impl.ir.Instruction.PhiInst;
import impl.ir.Instruction.RetInst;
import impl.ir.Instruction.SelectInst;
import impl.ir.Instruction.StoreInst;
import impl.ir.Module;
import impl.ir.Value;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Queue;
import java.util.Set;

/**
 * SPL 专用别名分析与过程间副作用分析（Alias & Mod-Ref Analysis）。
 *
 * SPL 语言不支持取地址运算符 (&) 与任意指针类型，指针仅来源于全局变量、局部 alloca、数组形参与 GEP。
 * 基于四条严格保真规则判断别名：{NO_ALIAS, MAY_ALIAS, MUST_ALIAS}，并自底向上不动点求解各函数的读写副作用。
 */
public final class AliasAnalysis {

    public enum AliasResult {
        NO_ALIAS,
        MAY_ALIAS,
        MUST_ALIAS
    }

    public static final class SideEffectInfo {
        public boolean hasIO;
        public boolean readsMemory;
        public boolean writesMemory;
        public boolean isRecursive;
        public final Set<GlobalVar> readGlobals = new HashSet<>();
        public final Set<GlobalVar> writtenGlobals = new HashSet<>();
        public final Set<Integer> writtenParamIndices = new HashSet<>();
        public final Set<Integer> readParamIndices = new HashSet<>();
        public boolean writesUnknownNonGlobal;
        public boolean readsUnknownNonGlobal;

        public boolean isPure() {
            return !hasIO && !readsMemory && !writesMemory;
        }

        public boolean isReadOnly() {
            return !hasIO && !writesMemory;
        }
    }

    private final Set<AllocaInst> escapedAllocas = new HashSet<>();

    public AliasAnalysis(Function fn) {
        if (fn.isDeclaration()) return;
        for (BasicBlock bb : fn.getBlocks()) {
            for (Instruction inst : bb.getInstructions()) {
                if (inst instanceof CallInst call) {
                    for (Value arg : call.getOperands()) {
                        Value base = underlyingObject(arg);
                        if (base instanceof AllocaInst a) {
                            escapedAllocas.add(a);
                        }
                    }
                } else if (inst instanceof StoreInst s) {
                    Value base = underlyingObject(s.getVal());
                    if (base instanceof AllocaInst a) {
                        escapedAllocas.add(a);
                    }
                } else if (inst instanceof PhiInst || inst instanceof SelectInst || inst instanceof RetInst) {
                    for (Value op : inst.getOperands()) {
                        Value base = underlyingObject(op);
                        if (base instanceof AllocaInst a) {
                            escapedAllocas.add(a);
                        }
                    }
                }
            }
        }
    }

    public boolean isEscaped(AllocaInst alloca) {
        return escapedAllocas.contains(alloca);
    }

    public static Value underlyingObject(Value ptr) {
        Value cur = ptr;
        for (int depth = 0; depth < 64; depth++) {
            if (cur instanceof GetElementPtrInst gep) {
                cur = gep.getBasePtr();
            } else {
                break;
            }
        }
        return cur;
    }

    private record DecomposedPtr(Value base, List<Value> indices, boolean cleanPath) {}

    private static DecomposedPtr decompose(Value ptr) {
        List<GetElementPtrInst> chain = new ArrayList<>();
        Value cur = ptr;
        boolean clean = true;
        for (int depth = 0; depth < 64; depth++) {
            if (cur instanceof GetElementPtrInst gep) {
                if (gep.getNumIndices() >= 1 && gep.getIndex(0) instanceof ConstInt c0 && c0.isZero()) {
                    chain.add(gep);
                } else {
                    clean = false;
                }
                cur = gep.getBasePtr();
            } else {
                break;
            }
        }
        List<Value> indices = new ArrayList<>();
        if (clean) {
            for (int i = chain.size() - 1; i >= 0; i--) {
                GetElementPtrInst gep = chain.get(i);
                for (int j = 1; j < gep.getNumIndices(); j++) {
                    indices.add(gep.getIndex(j));
                }
            }
        }
        return new DecomposedPtr(cur, indices, clean);
    }

    public AliasResult alias(Value p1, Value p2) {
        if (p1.equals(p2)) {
            return AliasResult.MUST_ALIAS;
        }
        DecomposedPtr d1 = decompose(p1);
        DecomposedPtr d2 = decompose(p2);
        Value b1 = d1.base();
        Value b2 = d2.base();

        // 规则 1：不同全局变量绝不别名
        if (b1 instanceof GlobalVar && b2 instanceof GlobalVar && b1 != b2) {
            return AliasResult.NO_ALIAS;
        }

        // 规则 2：未逃逸局部 alloca 与任何其他对象绝不别名
        if (b1 instanceof AllocaInst a1 && !escapedAllocas.contains(a1)) {
            if ((b2 instanceof GlobalVar || b2 instanceof Param || b2 instanceof AllocaInst) && b1 != b2) {
                return AliasResult.NO_ALIAS;
            }
        }
        if (b2 instanceof AllocaInst a2 && !escapedAllocas.contains(a2)) {
            if ((b1 instanceof GlobalVar || b1 instanceof Param || b1 instanceof AllocaInst) && b1 != b2) {
                return AliasResult.NO_ALIAS;
            }
        }

        // 规则 3 & 4：相同基址的结构化索引路径比较
        if (b1 == b2 && d1.cleanPath() && d2.cleanPath()) {
            int minLen = Math.min(d1.indices().size(), d2.indices().size());
            for (int i = 0; i < minLen; i++) {
                Value idx1 = d1.indices().get(i);
                Value idx2 = d2.indices().get(i);
                if (idx1 instanceof ConstInt c1 && idx2 instanceof ConstInt c2 && !c1.equals(c2)) {
                    return AliasResult.NO_ALIAS;
                }
            }
            if (d1.indices().size() == d2.indices().size() && d1.indices().equals(d2.indices())) {
                return AliasResult.MUST_ALIAS;
            }
        }
        return AliasResult.MAY_ALIAS;
    }

    /** 分析模块内每个函数的副作用、IO、读写全局变量集合及递归属性。 */
    public static Map<Function, SideEffectInfo> analyzeModule(Module module) {
        Map<Function, SideEffectInfo> infoMap = new HashMap<>();
        Map<Function, Set<Function>> callGraph = new HashMap<>();

        for (Function fn : module.getFunctions()) {
            SideEffectInfo info = new SideEffectInfo();
            infoMap.put(fn, info);
            callGraph.put(fn, new HashSet<>());
            if (fn.isDeclaration()) {
                if ("read".equals(fn.getName()) || "write".equals(fn.getName())) {
                    info.hasIO = true;
                    info.readsMemory = true;
                    info.writesMemory = true;
                }
                continue;
            }

            for (BasicBlock bb : fn.getBlocks()) {
                for (Instruction inst : bb.getInstructions()) {
                    if (inst instanceof LoadInst l) {
                        Value base = underlyingObject(l.getPtr());
                        if (!(base instanceof AllocaInst)) {
                            info.readsMemory = true;
                            if (base instanceof GlobalVar gv) {
                                info.readGlobals.add(gv);
                            } else if (base instanceof Param p) {
                                info.readParamIndices.add(p.getIndex());
                            } else {
                                info.readsUnknownNonGlobal = true;
                            }
                        }
                    } else if (inst instanceof StoreInst s) {
                        Value base = underlyingObject(s.getPtr());
                        if (!(base instanceof AllocaInst)) {
                            info.writesMemory = true;
                            if (base instanceof GlobalVar gv) {
                                info.writtenGlobals.add(gv);
                            } else if (base instanceof Param p) {
                                info.writtenParamIndices.add(p.getIndex());
                            } else {
                                info.writesUnknownNonGlobal = true;
                            }
                        }
                    } else if (inst instanceof MemSetInst ms) {
                        Value base = underlyingObject(ms.getDestPtr());
                        if (!(base instanceof AllocaInst)) {
                            info.writesMemory = true;
                            if (base instanceof GlobalVar gv) info.writtenGlobals.add(gv);
                            else if (base instanceof Param p) info.writtenParamIndices.add(p.getIndex());
                            else info.writesUnknownNonGlobal = true;
                        }
                    } else if (inst instanceof MemCpyInst mc) {
                        Value dstBase = underlyingObject(mc.getDestPtr());
                        if (!(dstBase instanceof AllocaInst)) {
                            info.writesMemory = true;
                            if (dstBase instanceof GlobalVar gv) info.writtenGlobals.add(gv);
                            else if (dstBase instanceof Param p) info.writtenParamIndices.add(p.getIndex());
                            else info.writesUnknownNonGlobal = true;
                        }
                        Value srcBase = underlyingObject(mc.getSrcPtr());
                        if (!(srcBase instanceof AllocaInst)) {
                            info.readsMemory = true;
                            if (srcBase instanceof GlobalVar gv) info.readGlobals.add(gv);
                            else if (srcBase instanceof Param p) info.readParamIndices.add(p.getIndex());
                            else info.readsUnknownNonGlobal = true;
                        }
                    } else if (inst instanceof CallInst call) {
                        callGraph.get(fn).add(call.getCallee());
                    }
                }
            }
        }

        // 递归判定（调用图 BFS 是否能回到自身）
        for (Function fn : module.getFunctions()) {
            if (fn.isDeclaration()) continue;
            Set<Function> seen = new HashSet<>();
            Queue<Function> q = new ArrayDeque<>(callGraph.getOrDefault(fn, Set.of()));
            while (!q.isEmpty()) {
                Function cur = q.poll();
                if (cur == fn) {
                    infoMap.get(fn).isRecursive = true;
                    break;
                }
                if (seen.add(cur)) {
                    q.addAll(callGraph.getOrDefault(cur, Set.of()));
                }
            }
        }

        // 不动点沿调用图传播副作用
        boolean changed;
        do {
            changed = false;
            for (Function fn : module.getFunctions()) {
                if (fn.isDeclaration()) continue;
                SideEffectInfo callerInfo = infoMap.get(fn);
                for (BasicBlock bb : fn.getBlocks()) {
                    for (Instruction inst : bb.getInstructions()) {
                        if (!(inst instanceof CallInst call)) continue;
                        SideEffectInfo calleeInfo = infoMap.get(call.getCallee());
                        if (calleeInfo == null) continue;

                        if (calleeInfo.hasIO && !callerInfo.hasIO) {
                            callerInfo.hasIO = true;
                            changed = true;
                        }
                        if (calleeInfo.readsMemory && !callerInfo.readsMemory) {
                            callerInfo.readsMemory = true;
                            changed = true;
                        }
                        if (calleeInfo.writesMemory && !callerInfo.writesMemory) {
                            callerInfo.writesMemory = true;
                            changed = true;
                        }
                        if (callerInfo.readGlobals.addAll(calleeInfo.readGlobals)) changed = true;
                        if (callerInfo.writtenGlobals.addAll(calleeInfo.writtenGlobals)) changed = true;
                        if (calleeInfo.readsUnknownNonGlobal && !callerInfo.readsUnknownNonGlobal) {
                            callerInfo.readsUnknownNonGlobal = true;
                            changed = true;
                        }
                        if (calleeInfo.writesUnknownNonGlobal && !callerInfo.writesUnknownNonGlobal) {
                            callerInfo.writesUnknownNonGlobal = true;
                            changed = true;
                        }

                        // 将 callee 对某数组形参的读写映射到 caller 传入的实参对象（快照防止自递归时并发修改）
                        List<Integer> calleeWritten = new ArrayList<>(calleeInfo.writtenParamIndices);
                        for (int idx : calleeWritten) {
                            if (idx < call.getNumArgs()) {
                                Value base = underlyingObject(call.getArg(idx));
                                if (base instanceof GlobalVar gv && callerInfo.writtenGlobals.add(gv)) {
                                    changed = true;
                                } else if (base instanceof Param p && callerInfo.writtenParamIndices.add(p.getIndex())) {
                                    changed = true;
                                } else if (!(base instanceof AllocaInst || base instanceof GlobalVar || base instanceof Param)) {
                                    if (!callerInfo.writesUnknownNonGlobal) {
                                        callerInfo.writesUnknownNonGlobal = true;
                                        changed = true;
                                    }
                                }
                            }
                        }
                        List<Integer> calleeRead = new ArrayList<>(calleeInfo.readParamIndices);
                        for (int idx : calleeRead) {
                            if (idx < call.getNumArgs()) {
                                Value base = underlyingObject(call.getArg(idx));
                                if (base instanceof GlobalVar gv && callerInfo.readGlobals.add(gv)) {
                                    changed = true;
                                } else if (base instanceof Param p && callerInfo.readParamIndices.add(p.getIndex())) {
                                    changed = true;
                                } else if (!(base instanceof AllocaInst || base instanceof GlobalVar || base instanceof Param)) {
                                    if (!callerInfo.readsUnknownNonGlobal) {
                                        callerInfo.readsUnknownNonGlobal = true;
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        } while (changed);

        return Collections.unmodifiableMap(infoMap);
    }

    /** 判定对 ptr 指向位置的已知状态是否会被 call 破坏。 */
    public boolean callMayModify(CallInst call, Value ptr, Map<Function, SideEffectInfo> sideEffects) {
        SideEffectInfo info = sideEffects.get(call.getCallee());
        if (info == null || info.isReadOnly()) return false;

        Value base = underlyingObject(ptr);
        if (base instanceof AllocaInst a && !escapedAllocas.contains(a)) {
            return false;
        }
        if (base instanceof GlobalVar gv) {
            if (info.writtenGlobals.contains(gv)) return true;
            for (int idx : info.writtenParamIndices) {
                if (idx < call.getNumArgs() && alias(ptr, call.getArg(idx)) != AliasResult.NO_ALIAS) {
                    return true;
                }
            }
            return false;
        }
        if (info.writesUnknownNonGlobal || !info.writtenGlobals.isEmpty()) {
            // 若 ptr 本身不可能是 global，可继续缩小；为安全保守，对未知指针检查 writtenUnknown/writtenParam
            if (base instanceof Param || !(base instanceof AllocaInst)) {
                return true;
            }
        }
        for (int idx : info.writtenParamIndices) {
            if (idx < call.getNumArgs() && alias(ptr, call.getArg(idx)) != AliasResult.NO_ALIAS) {
                return true;
            }
        }
        // 已逃逸 alloca 可能在 call 中通过传出的参数指针被写入
        if (base instanceof AllocaInst) {
            for (int i = 0; i < call.getNumArgs(); i++) {
                if (alias(ptr, call.getArg(i)) != AliasResult.NO_ALIAS && info.writtenParamIndices.contains(i)) {
                    return true;
                }
            }
            return info.writesUnknownNonGlobal;
        }
        return true;
    }

    /** 判定 call 是否可能读取 ptr 指向的对象（供 DSE 使用）。 */
    public boolean callMayRead(CallInst call, Value ptr, Map<Function, SideEffectInfo> sideEffects) {
        SideEffectInfo info = sideEffects.get(call.getCallee());
        if (info == null) return true;
        if (info.isPure()) return false;

        Value base = underlyingObject(ptr);
        if (base instanceof AllocaInst a && !escapedAllocas.contains(a)) {
            return false;
        }
        if (base instanceof GlobalVar gv) {
            if (info.readGlobals.contains(gv)) return true;
            for (int idx : info.readParamIndices) {
                if (idx < call.getNumArgs() && alias(ptr, call.getArg(idx)) != AliasResult.NO_ALIAS) {
                    return true;
                }
            }
            return false;
        }
        if (info.readsUnknownNonGlobal) return true;
        for (int idx : info.readParamIndices) {
            if (idx < call.getNumArgs() && alias(ptr, call.getArg(idx)) != AliasResult.NO_ALIAS) {
                return true;
            }
        }
        return !(base instanceof AllocaInst);
    }
}
