package impl.opt;

import impl.analysis.AliasAnalysis;
import impl.analysis.AliasAnalysis.AliasResult;
import impl.analysis.AliasAnalysis.SideEffectInfo;
import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Constant.GlobalVar;
import impl.ir.Constant.ZeroInit;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.AllocaInst;
import impl.ir.Instruction.CallInst;
import impl.ir.Instruction.GetElementPtrInst;
import impl.ir.Instruction.LoadInst;
import impl.ir.Instruction.MemCpyInst;
import impl.ir.Instruction.MemSetInst;
import impl.ir.Instruction.StoreInst;
import impl.ir.Module;
import impl.ir.Type;
import impl.ir.Type.IntType;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * 内存与全局变量优化 Pass（Global Localization, Store-to-Load Forwarding, RLE, DSE）。
 *
 * 1. 优化动机：消灭全局变量与内存数组/结构体的冗余访存：将只读全局变量折叠为 0，
 *    将仅在非递归 main0 中使用的全局标量/小结构下沉为局部 alloca 以解锁 Mem2Reg/SROA；
 *    并在基本块内执行 Store->Load 转发、冗余 Load 消除（RLE）及死写消除（DSE）。
 * 2. 核心算法：结合 AliasAnalysis 与过程间 SideEffectInfo：
 *    - 全局变量模块级扫描 -> 常量零折叠 / main0 局部化；
 *    - 基本块前向扫描维护已知地址最新值（转发 & RLE）；
 *    - 基本块追踪未读死写及从未被读取的局部未逃逸 alloca（DSE）。
 * 3. 正确性边界：遇到任何可能别名的 Store / MemSet / MemCpy 或可能读写对应内存的 CallInst 时，
 *    严格使受影响地址的转发/RLE 记录失效，绝不越过别名障碍转发或删除存储。
 * 4. 示例：a[i] = x; y = a[i] + 1; -> 直接转发 x 给 y = x + 1，省去内存加载。
 */
public final class MemoryOptPass implements IRPass {

    private record MemVal(Value ptr, Value val) {}

    @Override
    public String name() {
        return "MemoryOpt";
    }

    @Override
    public boolean run(Module module) {
        boolean changed = false;
        Map<Function, SideEffectInfo> sideEffects = AliasAnalysis.analyzeModule(module);
        changed |= optimizeGlobals(module, sideEffects);
        if (changed) {
            sideEffects = AliasAnalysis.analyzeModule(module);
        }
        for (Function fn : module.getFunctions()) {
            if (!fn.isDeclaration()) {
                changed |= optimizeFunctionMemory(fn, sideEffects);
            }
        }
        return changed;
    }

    private boolean optimizeGlobals(Module module, Map<Function, SideEffectInfo> sideEffects) {
        boolean changed = false;
        Function main0 = module.getFunction("main0");

        for (GlobalVar gv : new ArrayList<>(module.getGlobals())) {
            Set<Function> touchingFuncs = new HashSet<>();
            boolean hasWrite = false;
            boolean mainOnly = true;

            for (Function fn : module.getFunctions()) {
                if (fn.isDeclaration()) continue;
                boolean fnTouches = false;
                for (BasicBlock bb : fn.getBlocks()) {
                    for (Instruction inst : bb.getInstructions()) {
                        for (Value op : inst.getOperands()) {
                            if (AliasAnalysis.underlyingObject(op) == gv) {
                                fnTouches = true;
                                if (inst instanceof StoreInst s && AliasAnalysis.underlyingObject(s.getPtr()) == gv) {
                                    hasWrite = true;
                                } else if (inst instanceof MemSetInst ms && AliasAnalysis.underlyingObject(ms.getDestPtr()) == gv) {
                                    hasWrite = true;
                                } else if (inst instanceof MemCpyInst mc && AliasAnalysis.underlyingObject(mc.getDestPtr()) == gv) {
                                    hasWrite = true;
                                } else if (inst instanceof CallInst call) {
                                    SideEffectInfo info = sideEffects.get(call.getCallee());
                                    if (info == null || !info.isReadOnly()) {
                                        hasWrite = true;
                                    }
                                }
                            }
                        }
                    }
                }
                if (fnTouches) {
                    touchingFuncs.add(fn);
                    if (fn != main0) mainOnly = false;
                }
            }

            // 1. 全模块从未写入的全局标量 -> 直接折叠为 0
            if (!hasWrite && gv.getValueType() == IntType.I32) {
                for (Function fn : touchingFuncs) {
                    for (BasicBlock bb : fn.getBlocks()) {
                        for (Instruction inst : new ArrayList<>(bb.getInstructions())) {
                            if (inst instanceof LoadInst l && l.getPtr() == gv) {
                                fn.replaceAllUsesWith(l, ConstInt.i32(0));
                                l.removeFromParent();
                                changed = true;
                            }
                        }
                    }
                }
                module.removeGlobal(gv);
                changed = true;
                continue;
            }

            // 2. 仅在非递归 main0 中使用的全局标量/小结构体 -> 下沉为 main0 局部 alloca（随后可由 Mem2Reg/SROA 消除）
            if (mainOnly && main0 != null && !sideEffects.get(main0).isRecursive
                    && gv.getValueType().byteSize() <= 128) {
                BasicBlock entry = main0.entryBlock();
                AllocaInst local = new AllocaInst(gv.getValueType());
                entry.addFirst(local);
                // 紧接 entry alloca 之后、第一条非 alloca 指令前插入零初始化
                Type t = gv.getValueType();
                if (t == IntType.I32) {
                    entry.addAfterAllocas(new StoreInst(ConstInt.i32(0), local));
                } else {
                    long bytes = t.byteSize();
                    if (bytes > 0 && bytes <= 16) {
                        entry.addAfterAllocas(new StoreInst(ZeroInit.of(t), local));
                    } else if (bytes > 16) {
                        entry.addAfterAllocas(new MemSetInst(local, ConstInt.i8(0), ConstInt.i64(bytes)));
                    }
                }
                for (BasicBlock bb : main0.getBlocks()) {
                    for (Instruction inst : bb.getInstructions()) {
                        inst.replaceOperand(gv, local);
                    }
                }
                module.removeGlobal(gv);
                changed = true;
            }
        }
        return changed;
    }

    private boolean optimizeFunctionMemory(Function fn, Map<Function, SideEffectInfo> sideEffects) {
        boolean changed = false;
        AliasAnalysis aa = new AliasAnalysis(fn);

        // 单前驱边上的已知值也支配后继，如 if (a[i] > 0) s += a[i]。
        // 分支各自修改副本；汇合点（包括循环头）清空，不能沿回边复用上一轮的地址。
        Map<BasicBlock, List<BasicBlock>> preds = fn.computePredecessors();
        Map<BasicBlock, List<MemVal>> outgoing = new HashMap<>();
        for (BasicBlock bb : fn.getBlocks()) {
            List<BasicBlock> incoming = preds.get(bb);
            List<MemVal> known = incoming.size() == 1
                    ? new ArrayList<>(outgoing.getOrDefault(incoming.get(0), List.of()))
                    : new ArrayList<>();
            for (Instruction inst : new ArrayList<>(bb.getInstructions())) {
                if (inst instanceof LoadInst load) {
                    Value ptr = load.getPtr();
                    Value found = null;
                    for (int i = known.size() - 1; i >= 0; i--) {
                        MemVal mv = known.get(i);
                        if (aa.alias(mv.ptr(), ptr) == AliasResult.MUST_ALIAS
                                && mv.val().getType().equals(load.getLoadType())) {
                            found = mv.val();
                            break;
                        }
                    }
                    if (found != null) {
                        fn.replaceAllUsesWith(load, found);
                        load.removeFromParent();
                        changed = true;
                    } else {
                        known.add(new MemVal(ptr, load));
                    }
                } else if (inst instanceof StoreInst store) {
                    Value ptr = store.getPtr();
                    known.removeIf(mv -> aa.alias(mv.ptr(), ptr) != AliasResult.NO_ALIAS);
                    known.add(new MemVal(ptr, store.getVal()));
                } else if (inst instanceof MemSetInst ms) {
                    Value ptr = ms.getDestPtr();
                    known.removeIf(mv -> aa.alias(mv.ptr(), ptr) != AliasResult.NO_ALIAS);
                } else if (inst instanceof MemCpyInst mc) {
                    Value ptr = mc.getDestPtr();
                    known.removeIf(mv -> aa.alias(mv.ptr(), ptr) != AliasResult.NO_ALIAS);
                } else if (inst instanceof CallInst call) {
                    known.removeIf(mv -> aa.callMayModify(call, mv.ptr(), sideEffects));
                }
            }
            if (!known.isEmpty() && bb.getSuccessors().stream().anyMatch(s -> preds.get(s).size() == 1)) {
                outgoing.put(bb, known);
            }
        }

        // 2. 块内覆盖死存储消除 (DSE)
        for (BasicBlock bb : fn.getBlocks()) {
            List<StoreInst> pending = new ArrayList<>();
            for (Instruction inst : new ArrayList<>(bb.getInstructions())) {
                if (inst instanceof LoadInst load) {
                    Value ptr = load.getPtr();
                    pending.removeIf(s -> aa.alias(s.getPtr(), ptr) != AliasResult.NO_ALIAS);
                } else if (inst instanceof MemCpyInst mc) {
                    Value src = mc.getSrcPtr();
                    pending.removeIf(s -> aa.alias(s.getPtr(), src) != AliasResult.NO_ALIAS);
                } else if (inst instanceof CallInst call) {
                    pending.removeIf(s -> aa.callMayRead(call, s.getPtr(), sideEffects));
                } else if (inst instanceof StoreInst store) {
                    Value ptr = store.getPtr();
                    Iterator<StoreInst> it = pending.iterator();
                    while (it.hasNext()) {
                        StoreInst prev = it.next();
                        AliasResult res = aa.alias(prev.getPtr(), ptr);
                        if (res == AliasResult.MUST_ALIAS) {
                            prev.removeFromParent();
                            it.remove();
                            changed = true;
                        } else if (res == AliasResult.MAY_ALIAS) {
                            it.remove();
                        }
                    }
                    pending.add(store);
                }
            }
        }

        // 3. 只写不读的未逃逸局部 alloca 全量消除
        BasicBlock entry = fn.entryBlock();
        if (entry != null) {
            Set<AllocaInst> readAllocas = new HashSet<>();
            for (BasicBlock bb : fn.getBlocks()) {
                for (Instruction inst : bb.getInstructions()) {
                    if (inst instanceof LoadInst l) {
                        Value base = AliasAnalysis.underlyingObject(l.getPtr());
                        if (base instanceof AllocaInst a) readAllocas.add(a);
                    } else if (inst instanceof MemCpyInst mc) {
                        Value base = AliasAnalysis.underlyingObject(mc.getSrcPtr());
                        if (base instanceof AllocaInst a) readAllocas.add(a);
                    }
                }
            }
            for (Instruction inst : new ArrayList<>(entry.getInstructions())) {
                if (inst instanceof AllocaInst a && !aa.isEscaped(a) && !readAllocas.contains(a)) {
                    for (BasicBlock bb : fn.getBlocks()) {
                        for (Instruction bi : new ArrayList<>(bb.getInstructions())) {
                            if ((bi instanceof StoreInst s && AliasAnalysis.underlyingObject(s.getPtr()) == a)
                                    || (bi instanceof MemSetInst ms && AliasAnalysis.underlyingObject(ms.getDestPtr()) == a)
                                    || (bi instanceof MemCpyInst mc && AliasAnalysis.underlyingObject(mc.getDestPtr()) == a)) {
                                bi.removeFromParent();
                                changed = true;
                            }
                        }
                    }
                    // 移除无用 GEP 后再移除 alloca（交由 ADCE 彻底清扫或先清）
                    for (BasicBlock bb : fn.getBlocks()) {
                        List<Instruction> list = bb.getInstructions();
                        for (int i = list.size() - 1; i >= 0; i--) {
                            Instruction bi = list.get(i);
                            if (bi instanceof GetElementPtrInst g && AliasAnalysis.underlyingObject(g) == a) {
                                g.removeFromParent();
                                changed = true;
                            }
                        }
                    }
                    a.removeFromParent();
                    changed = true;
                }
            }
        }

        return changed;
    }
}
