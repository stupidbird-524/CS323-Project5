package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Constant.ZeroInit;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.AllocaInst;
import impl.ir.Instruction.ExtractValueInst;
import impl.ir.Instruction.GetElementPtrInst;
import impl.ir.Instruction.InsertValueInst;
import impl.ir.Instruction.LoadInst;
import impl.ir.Instruction.MemSetInst;
import impl.ir.Instruction.StoreInst;
import impl.ir.Module;
import impl.ir.Type;
import impl.ir.Type.ArrayType;
import impl.ir.Type.IntType;
import impl.ir.Type.StructType;
import impl.ir.Type.StructType.Field;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * 聚合体标量替换 Pass（Scalar Replacement of Aggregates, SROA）。
 *
 * 1. 优化动机：SPL 中局部结构体与仅用常量下标访问的小数组在入口处占用栈槽并频繁 GEP/load/store；
 *    将它们拆分为独立的 i32 标量 alloca 后，后续 Mem2Reg 可全部提升至 SSA 寄存器。
 * 2. 核心算法：递归检查 entry 中局部聚合 alloca 的全部使用链，仅当所有访问均通过编译期常量下标
 *    到达叶子字段/元素（或整块聚合读写/零填充）且不逃逸至函数调用或动态下标时，按叶子路径拆分为标量 alloca。
 * 3. 正确性边界：SPL 无取地址运算符 &，但数组参数会传递指针；因此一旦指针流入 CallInst 或非常量 GEP，
 *    保守放弃拆分；仅拆解 scalarIntCount <= 32 的局部结构体及常量下标小数组（<= 16 元素）。
 * 4. 示例：struct Point p; p.x = 1; p.y = 2; -> 拆为两个独立 i32 alloca，经 Mem2Reg 后直接变为常量 1, 2。
 */
public final class SROAPass implements IRPass {
    private static final int MAX_SCALAR_LEAVES = 32;
    private static final int MAX_ARRAY_SROA_LEN = 16;

    @Override
    public String name() {
        return "SROA";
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
        BasicBlock entry = fn.entryBlock();
        if (entry == null) return false;
        boolean changed = false;

        Map<Value, Set<Instruction>> useMap = fn.buildUseMap();
        List<AllocaInst> candidates = new ArrayList<>();
        for (Instruction inst : entry.getInstructions()) {
            if (inst instanceof AllocaInst alloca && isEligibleType(alloca.getAllocatedType())) {
                candidates.add(alloca);
            }
        }

        for (AllocaInst alloca : candidates) {
            if (alloca.getParent() == null) continue;
            Type allocType = alloca.getAllocatedType();
            long leafCount = allocType.scalarIntCount();

            if (leafCount == 0) {
                if (tryRemoveEmptyAggregate(alloca, useMap)) {
                    changed = true;
                }
                continue;
            }
            if (leafCount > MAX_SCALAR_LEAVES) continue;

            List<Instruction> deadInsts = new ArrayList<>();
            List<Runnable> rewriters = new ArrayList<>();
            Map<List<Integer>, AllocaInst> leafAllocas = new LinkedHashMap<>();

            if (!collectSafeUses(alloca, List.of(), allocType, useMap, deadInsts, rewriters, leafAllocas)) {
                continue;
            }

            // 为每个叶子路径在 entry 顶部创建独立标量 alloca
            List<List<Integer>> allPaths = new ArrayList<>();
            collectLeafPaths(allocType, new ArrayList<>(), allPaths);
            for (List<Integer> path : allPaths) {
                AllocaInst scalar = new AllocaInst(IntType.I32);
                entry.addFirst(scalar);
                leafAllocas.put(path, scalar);
            }

            // 重写全部叶子及聚合读写
            for (Runnable r : rewriters) {
                r.run();
            }
            // 从下向上移除原 GEP、load/store/memset 和聚合 alloca
            for (int i = deadInsts.size() - 1; i >= 0; i--) {
                deadInsts.get(i).removeFromParent();
            }
            alloca.removeFromParent();

            // 刷新 useMap 供后续候选使用
            useMap = fn.buildUseMap();
            changed = true;
        }
        return changed;
    }

    private static boolean isEligibleType(Type type) {
        if (type instanceof StructType st) {
            return st.scalarIntCount() <= MAX_SCALAR_LEAVES && !containsLargeArray(st);
        }
        if (type instanceof ArrayType at) {
            return at.length() <= MAX_ARRAY_SROA_LEN && at.scalarIntCount() <= MAX_SCALAR_LEAVES;
        }
        return false;
    }

    private static boolean containsLargeArray(Type type) {
        if (type instanceof ArrayType at) {
            return at.length() > MAX_ARRAY_SROA_LEN || containsLargeArray(at.element());
        }
        if (type instanceof StructType st) {
            for (Field f : st.getFields()) {
                if (containsLargeArray(f.type())) return true;
            }
        }
        return false;
    }

    private static void collectLeafPaths(Type type, List<Integer> prefix, List<List<Integer>> out) {
        if (type == IntType.I32) {
            out.add(List.copyOf(prefix));
        } else if (type instanceof ArrayType at) {
            for (int i = 0; i < at.length(); i++) {
                prefix.add(i);
                collectLeafPaths(at.element(), prefix, out);
                prefix.remove(prefix.size() - 1);
            }
        } else if (type instanceof StructType st) {
            for (Field f : st.getFields()) {
                prefix.add(f.index());
                collectLeafPaths(f.type(), prefix, out);
                prefix.remove(prefix.size() - 1);
            }
        }
    }

    private static boolean tryRemoveEmptyAggregate(AllocaInst alloca, Map<Value, Set<Instruction>> useMap) {
        List<Instruction> toDelete = new ArrayList<>();
        if (!collectEmptyUses(alloca, useMap, toDelete)) {
            return false;
        }
        for (Instruction inst : toDelete) {
            if (inst instanceof LoadInst l) {
                l.getParent().getParent().replaceAllUsesWith(l, new ZeroInit(l.getLoadType()));
            }
            inst.removeFromParent();
        }
        alloca.removeFromParent();
        return true;
    }

    private static boolean collectEmptyUses(Value ptr, Map<Value, Set<Instruction>> useMap, List<Instruction> out) {
        for (Instruction u : useMap.getOrDefault(ptr, Set.of())) {
            if (u instanceof LoadInst l && l.getPtr() == ptr) {
                out.add(l);
            } else if (u instanceof StoreInst s && s.getPtr() == ptr && s.getVal() != ptr) {
                out.add(s);
            } else if (u instanceof MemSetInst ms && ms.getDestPtr() == ptr) {
                out.add(ms);
            } else {
                return false;
            }
        }
        return true;
    }

    private boolean collectSafeUses(Value ptr,
                                    List<Integer> curPath,
                                    Type curType,
                                    Map<Value, Set<Instruction>> useMap,
                                    List<Instruction> deadInsts,
                                    List<Runnable> rewriters,
                                    Map<List<Integer>, AllocaInst> leafAllocas) {
        for (Instruction u : useMap.getOrDefault(ptr, Set.of())) {
            if (u instanceof GetElementPtrInst gep && gep.getBasePtr() == ptr) {
                if (gep.getNumIndices() < 2) return false;
                if (!(gep.getIndex(0) instanceof ConstInt c0) || !c0.isZero()) return false;

                List<Integer> nextPath = new ArrayList<>(curPath);
                Type nextType = curType;
                for (int i = 1; i < gep.getNumIndices(); i++) {
                    if (!(gep.getIndex(i) instanceof ConstInt ci)) return false;
                    long idx = ci.getValue();
                    if (nextType instanceof StructType st) {
                        if (idx < 0 || idx >= st.getFields().size()) return false;
                        nextPath.add((int) idx);
                        nextType = st.fieldAt((int) idx).type();
                    } else if (nextType instanceof ArrayType at) {
                        if (idx < 0 || idx >= at.length()) return false;
                        nextPath.add((int) idx);
                        nextType = at.element();
                    } else {
                        return false;
                    }
                }
                deadInsts.add(gep);
                if (!collectSafeUses(gep, List.copyOf(nextPath), nextType, useMap, deadInsts, rewriters, leafAllocas)) {
                    return false;
                }
            } else if (u instanceof LoadInst load && load.getPtr() == ptr) {
                if (!load.getLoadType().equals(curType)) return false;
                deadInsts.add(load);
                rewriters.add(() -> rewriteLoad(load, curPath, curType, leafAllocas));
            } else if (u instanceof StoreInst store && store.getPtr() == ptr && store.getVal() != ptr) {
                if (!store.getVal().getType().equals(curType)) return false;
                deadInsts.add(store);
                rewriters.add(() -> rewriteStore(store, curPath, curType, leafAllocas));
            } else if (u instanceof MemSetInst ms && ms.getDestPtr() == ptr
                    && ms.getByteVal() instanceof ConstInt bv && bv.isZero()
                    && ms.getLen() instanceof ConstInt len && len.getValue() == curType.byteSize()) {
                deadInsts.add(ms);
                rewriters.add(() -> rewriteMemSetZero(ms, curPath, curType, leafAllocas));
            } else {
                return false;
            }
        }
        return true;
    }

    private void rewriteLoad(LoadInst load, List<Integer> basePath, Type curType,
                             Map<List<Integer>, AllocaInst> leafAllocas) {
        BasicBlock bb = load.getParent();
        Function fn = bb.getParent();
        if (curType == IntType.I32) {
            LoadInst scalarLoad = new LoadInst(IntType.I32, leafAllocas.get(basePath));
            bb.insertBefore(load, scalarLoad);
            fn.replaceAllUsesWith(load, scalarLoad);
            return;
        }
        List<List<Integer>> relPaths = new ArrayList<>();
        collectLeafPaths(curType, new ArrayList<>(), relPaths);
        Value agg = ZeroInit.of(curType);
        for (List<Integer> rel : relPaths) {
            List<Integer> fullPath = new ArrayList<>(basePath.size() + rel.size());
            fullPath.addAll(basePath);
            fullPath.addAll(rel);
            LoadInst leafLoad = new LoadInst(IntType.I32, leafAllocas.get(fullPath));
            bb.insertBefore(load, leafLoad);
            InsertValueInst ins = new InsertValueInst(agg, leafLoad, rel);
            bb.insertBefore(load, ins);
            agg = ins;
        }
        fn.replaceAllUsesWith(load, agg);
    }

    private void rewriteStore(StoreInst store, List<Integer> basePath, Type curType,
                              Map<List<Integer>, AllocaInst> leafAllocas) {
        BasicBlock bb = store.getParent();
        Value val = store.getVal();
        if (curType == IntType.I32) {
            bb.insertBefore(store, new StoreInst(val, leafAllocas.get(basePath)));
            return;
        }
        List<List<Integer>> relPaths = new ArrayList<>();
        collectLeafPaths(curType, new ArrayList<>(), relPaths);
        for (List<Integer> rel : relPaths) {
            List<Integer> fullPath = new ArrayList<>(basePath.size() + rel.size());
            fullPath.addAll(basePath);
            fullPath.addAll(rel);
            AllocaInst dst = leafAllocas.get(fullPath);
            if (val instanceof ZeroInit) {
                bb.insertBefore(store, new StoreInst(ConstInt.i32(0), dst));
            } else {
                ExtractValueInst ext = new ExtractValueInst(IntType.I32, val, rel);
                bb.insertBefore(store, ext);
                bb.insertBefore(store, new StoreInst(ext, dst));
            }
        }
    }

    private void rewriteMemSetZero(MemSetInst ms, List<Integer> basePath, Type curType,
                                   Map<List<Integer>, AllocaInst> leafAllocas) {
        BasicBlock bb = ms.getParent();
        List<List<Integer>> relPaths = new ArrayList<>();
        collectLeafPaths(curType, new ArrayList<>(), relPaths);
        for (List<Integer> rel : relPaths) {
            List<Integer> fullPath = new ArrayList<>(basePath.size() + rel.size());
            fullPath.addAll(basePath);
            fullPath.addAll(rel);
            bb.insertBefore(ms, new StoreInst(ConstInt.i32(0), leafAllocas.get(fullPath)));
        }
    }
}
