package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Constant.Param;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.CallInst;
import impl.ir.Module;
import impl.ir.Type.IntType;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/**
 * 过程间常量传播 Pass（Interprocedural Constant Propagation, IPCP）。
 *
 * 1. 优化动机：对于内联预算之外（如递归或较大）的 internal 函数，若所有调用点在某个标量参数位置
 *    均传入同一个编译期常量（如固定模数或数组维度上限），直接将该常量传播到函数体，解锁内部常量折叠与除模削弱。
 * 2. 核心算法：扫描模块内所有 CallInst，统计每个 internal 函数的每个标量 i32 形参所接收的实参集合；
 *    若所有调用点传入完全相同的 ConstInt，则在被调函数中将对应 Param 替换为该常量。
 * 3. 正确性边界：仅处理非 main0 的 internal 函数，且要求至少存在一个调用点、所有调用点（含自递归调用）
 *    实参一致为同一常量；绝不改动外部可见函数与指针类型数组形参。
 * 4. 示例：int mod_pow(int x, int m) 所有调用点均传 m = 1000000007 -> 函数内 % m 化为魔数乘法。
 */
public final class IPCPPass implements IRPass {

    @Override
    public String name() {
        return "IPCP";
    }

    @Override
    public boolean run(Module module) {
        boolean anyChanged = false;
        boolean changed;
        do {
            changed = false;
            Map<Function, List<CallInst>> callSites = new HashMap<>();
            for (Function fn : module.getFunctions()) {
                if (!fn.isDeclaration()) {
                    callSites.put(fn, new ArrayList<>());
                }
            }
            for (Function fn : module.getFunctions()) {
                if (fn.isDeclaration()) continue;
                for (BasicBlock bb : fn.getBlocks()) {
                    for (Instruction inst : bb.getInstructions()) {
                        if (inst instanceof CallInst call) {
                            List<CallInst> list = callSites.get(call.getCallee());
                            if (list != null) {
                                list.add(call);
                            }
                        }
                    }
                }
            }

            for (Function fn : module.getFunctions()) {
                if (fn.isDeclaration() || fn.isExternal()) continue;
                List<CallInst> sites = callSites.getOrDefault(fn, List.of());
                if (sites.isEmpty()) continue;

                List<Param> params = fn.getParams();
                for (int idx = 0; idx < params.size(); idx++) {
                    Param p = params.get(idx);
                    if (p.getPointeeType() != null || p.getType() != IntType.I32) continue;

                    ConstInt common = null;
                    boolean uniformConst = true;
                    for (CallInst site : sites) {
                        Value arg = site.getArg(idx);
                        if (arg == p) continue; // 自递归透传同一形参不破坏常量一致性
                        if (!(arg instanceof ConstInt ci)) {
                            uniformConst = false;
                            break;
                        }
                        if (common == null) {
                            common = ci;
                        } else if (!common.equals(ci)) {
                            uniformConst = false;
                            break;
                        }
                    }
                    if (uniformConst && common != null) {
                        // 检查 fn 内部确实仍有对该 Param 的使用再替换
                        if (hasParamUse(fn, p)) {
                            fn.replaceAllUsesWith(p, common);
                            changed = true;
                            anyChanged = true;
                        }
                    }
                }
            }
        } while (changed);
        return anyChanged;
    }

    private static boolean hasParamUse(Function fn, Param p) {
        for (BasicBlock bb : fn.getBlocks()) {
            for (Instruction inst : bb.getInstructions()) {
                for (Value op : inst.getOperands()) {
                    if (op == p) return true;
                }
            }
        }
        return false;
    }
}
