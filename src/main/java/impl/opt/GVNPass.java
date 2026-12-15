package impl.opt;

import impl.analysis.AliasAnalysis;
import impl.analysis.AliasAnalysis.SideEffectInfo;
import impl.analysis.DominatorTree;
import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Constant.UndefValue;
import impl.ir.Constant.ZeroInit;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.BinaryInst;
import impl.ir.Instruction.CallInst;
import impl.ir.Instruction.CastInst;
import impl.ir.Instruction.GetElementPtrInst;
import impl.ir.Instruction.ICmpInst;
import impl.ir.Instruction.ICmpInst.Pred;
import impl.ir.Instruction.SelectInst;
import impl.ir.Module;
import impl.ir.Type;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/**
 * 全局值编号 Pass（Global Value Numbering / Scoped Dominator-Tree CSE）。
 *
 * 1. 优化动机：跨基本块消除重复纯计算、重复数组/结构体地址 GEP、重复比较以及支配路径上的重复纯函数调用，
 *    在魔数除法/取模降级之后还可以自动让 x / C 与 x % C 共享同一个魔数商。
 * 2. 核心算法：沿支配树前序遍历，维护作用域化的表达式哈希表；对可交换二元运算与对称比较规范化操作数序后查找复用。
 * 3. 正确性边界：严格沿支配树维护作用域栈（离开子树即撤回插入），确保替换值永远严格支配使用点；
 *    sdiv/srem 仅当先前支配路径上已执行过相同除法时才复用（此时除数非零与非溢出已被前驱确认）；
 *    普通内存 load 与带副作用调用不入纯表达式表。
 * 4. 示例：先后出现 a[i][j] 读取与写回，或 x / 7 与 x % 7 -> GEP 地址与魔数乘法仅算一次。
 */
public final class GVNPass implements IRPass {

    private record ExprKey(String tag, Object op, Type type, List<Object> args) {}

    @Override
    public String name() {
        return "GVN";
    }

    @Override
    public boolean run(Module module) {
        Map<Function, SideEffectInfo> sideEffects = AliasAnalysis.analyzeModule(module);
        boolean anyChanged = false;
        for (Function fn : module.getFunctions()) {
            if (!fn.isDeclaration()) {
                anyChanged |= runOnFunction(fn, sideEffects);
            }
        }
        return anyChanged;
    }

    private boolean runOnFunction(Function fn, Map<Function, SideEffectInfo> sideEffects) {
        DominatorTree dom = new DominatorTree(fn);
        BasicBlock entry = fn.entryBlock();
        if (entry == null) return false;
        Map<ExprKey, Value> table = new HashMap<>();
        return visitBlock(entry, dom, fn, sideEffects, table);
    }

    private boolean visitBlock(BasicBlock bb, DominatorTree dom, Function fn,
                               Map<Function, SideEffectInfo> sideEffects,
                               Map<ExprKey, Value> table) {
        boolean changed = false;
        List<ExprKey> addedKeys = new ArrayList<>();

        for (Instruction inst : new ArrayList<>(bb.getInstructions())) {
            if (inst.getParent() == null) continue;
            ExprKey key = buildKey(inst, sideEffects);
            if (key == null) continue;

            Value existing = table.get(key);
            if (existing != null) {
                fn.replaceAllUsesWith(inst, existing);
                inst.removeFromParent();
                changed = true;
            } else {
                table.put(key, inst);
                addedKeys.add(key);
            }
        }

        for (BasicBlock child : dom.getChildren(bb)) {
            changed |= visitBlock(child, dom, fn, sideEffects, table);
        }

        for (ExprKey k : addedKeys) {
            table.remove(k);
        }
        return changed;
    }

    private static ExprKey buildKey(Instruction inst, Map<Function, SideEffectInfo> sideEffects) {
        if (inst instanceof BinaryInst bin) {
            Value l = bin.getLhs();
            Value r = bin.getRhs();
            if (bin.getOp().isCommutative() && compareOrder(l, r) > 0) {
                Value tmp = l;
                l = r;
                r = tmp;
            }
            return new ExprKey("BIN", bin.getOp(), bin.getType(), List.of(keyOf(l), keyOf(r)));
        }
        if (inst instanceof ICmpInst icmp) {
            Pred pred = icmp.getPred();
            Value l = icmp.getLhs();
            Value r = icmp.getRhs();
            if (pred == Pred.SGT || pred == Pred.SGE || pred == Pred.UGT || pred == Pred.UGE) {
                pred = pred.swap();
                Value tmp = l;
                l = r;
                r = tmp;
            } else if ((pred == Pred.EQ || pred == Pred.NE) && compareOrder(l, r) > 0) {
                Value tmp = l;
                l = r;
                r = tmp;
            }
            return new ExprKey("ICMP", pred, icmp.getType(), List.of(keyOf(l), keyOf(r)));
        }
        if (inst instanceof CastInst cast) {
            return new ExprKey("CAST", cast.getOp(), cast.getType(), List.of(keyOf(cast.getSrc())));
        }
        if (inst instanceof SelectInst sel) {
            return new ExprKey("SEL", null, sel.getType(),
                    List.of(keyOf(sel.getCond()), keyOf(sel.getTrueVal()), keyOf(sel.getFalseVal())));
        }
        if (inst instanceof GetElementPtrInst gep) {
            List<Object> args = new ArrayList<>(gep.getNumOperands() + 1);
            args.add(gep.getSourceType());
            for (Value op : gep.getOperands()) {
                args.add(keyOf(op));
            }
            return new ExprKey("GEP", gep.getResultPointeeType(), gep.getType(), args);
        }
        if (inst instanceof CallInst call) {
            SideEffectInfo info = sideEffects.get(call.getCallee());
            if (info != null && info.isPure()) {
                List<Object> args = new ArrayList<>(call.getNumArgs());
                for (Value arg : call.getOperands()) {
                    args.add(keyOf(arg));
                }
                return new ExprKey("CALL", call.getCallee(), call.getType(), args);
            }
        }
        return null;
    }

    private static Object keyOf(Value v) {
        return v;
    }

    private static int compareOrder(Value a, Value b) {
        boolean aLit = a instanceof ConstInt || a instanceof ZeroInit || a instanceof UndefValue;
        boolean bLit = b instanceof ConstInt || b instanceof ZeroInit || b instanceof UndefValue;
        if (aLit != bLit) {
            // 始终把字面量常量放右侧，避免新 ConstInt 实例的 identityHashCode 破坏确定性 CSE
            return aLit ? 1 : -1;
        }
        if (a instanceof ConstInt ca && b instanceof ConstInt cb) {
            int typeCmp = Integer.compare(ca.getIntType().ordinal(), cb.getIntType().ordinal());
            return typeCmp != 0 ? typeCmp : Long.compare(ca.getValue(), cb.getValue());
        }
        int h1 = System.identityHashCode(a);
        int h2 = System.identityHashCode(b);
        return Integer.compare(h1, h2);
    }
}
