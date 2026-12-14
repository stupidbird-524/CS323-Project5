package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.BinaryInst;
import impl.ir.Instruction.BinaryInst.Op;
import impl.ir.Module;
import impl.ir.Type.IntType;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/**
 * 动态除模共享商 Pass（Dynamic Div/Rem Quotient Sharing）。
 *
 * 1. 优化动机：在 clang -O0 下，x86-64 FastISel 对每条 sdiv 和 srem 各自生成一条硬件 idiv 指令。
 *    同一基本块内对相同操作数 (x, d) 同时求商和余数时，令 q = x / d、r = x - q * d 可省去一半 idiv。
 * 2. 核心算法：在单基本块内按序扫描，跳过常量除数（由 StrengthReduction 与 GVN 最优处理）：
 *    - 若 sdiv(x, d) 在前、srem(x, d) 在后，直接将 srem 替换为 x - q * d；
 *    - 若 srem(x, d) 在前、sdiv(x, d) 在后且两者之间无副作用指令，在 srem 处就地计算 q = x / d，
 *      将 srem 替换为 x - q * d，并复用 q 消除后续 sdiv。
 * 3. 正确性边界：仅在同一基本块内原本双方必定执行时变换，绝不把除法跨越条件分支或副作用指令移动；
 *    因为 x / d 与 x % d 具有完全相同的除零与 INT_MIN / -1 陷阱条件，且乘法与减法不引入新陷阱。
 * 4. 示例：q = i / d; r = i % d; -> q = i / d; r = i - q * d;（idiv 减半）。
 */
public final class DivRemCombinePass implements IRPass {

    private record DivKey(Value lhs, Value rhs) {}

    @Override
    public String name() {
        return "DivRemCombine";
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
        boolean changed = false;
        for (BasicBlock bb : fn.getBlocks()) {
            changed |= runOnBlock(fn, bb);
        }
        return changed;
    }

    private boolean runOnBlock(Function fn, BasicBlock bb) {
        boolean changed = false;
        Map<DivKey, Value> knownDivs = new HashMap<>();
        Map<DivKey, List<BinaryInst>> pendingRems = new HashMap<>();

        List<Instruction> insts = new ArrayList<>(bb.getInstructions());
        for (Instruction inst : insts) {
            if (inst.getParent() == null) continue;
            if (inst.hasSideEffects() && !inst.isTerminator()) {
                // 避免将后续 sdiv 跨越副作用指令提前到早先的 srem 处
                pendingRems.clear();
            }

            if (!(inst instanceof BinaryInst bin) || bin.getType() != IntType.I32) {
                continue;
            }
            if (bin.getOp() != Op.SDIV && bin.getOp() != Op.SREM) {
                continue;
            }
            Value lhs = bin.getLhs();
            Value rhs = bin.getRhs();
            // 常量除数交由 StrengthReduction（如 x & 7 或魔数乘法），不在此转为乘法+减法
            if (rhs instanceof ConstInt) {
                continue;
            }

            DivKey key = new DivKey(lhs, rhs);
            if (bin.getOp() == Op.SDIV) {
                Value prevQ = knownDivs.get(key);
                if (prevQ != null) {
                    fn.replaceAllUsesWith(bin, prevQ);
                    bin.removeFromParent();
                    changed = true;
                    continue;
                }
                List<BinaryInst> rems = pendingRems.remove(key);
                if (rems != null && !rems.isEmpty()) {
                    // 在第一个 srem 处执行一次 sdiv，并用 q 替换所有早先 srem 与当前 sdiv
                    BinaryInst firstRem = rems.get(0);
                    BinaryInst q = new BinaryInst(Op.SDIV, IntType.I32, lhs, rhs);
                    bb.insertBefore(firstRem, q);
                    for (BinaryInst rem : rems) {
                        BinaryInst mul = new BinaryInst(Op.MUL, IntType.I32, q, rhs);
                        BinaryInst sub = new BinaryInst(Op.SUB, IntType.I32, lhs, mul);
                        bb.insertBefore(rem, mul);
                        bb.insertBefore(rem, sub);
                        fn.replaceAllUsesWith(rem, sub);
                        rem.removeFromParent();
                    }
                    fn.replaceAllUsesWith(bin, q);
                    bin.removeFromParent();
                    knownDivs.put(key, q);
                    changed = true;
                } else {
                    knownDivs.put(key, bin);
                }
            } else {
                Value q = knownDivs.get(key);
                if (q != null) {
                    BinaryInst mul = new BinaryInst(Op.MUL, IntType.I32, q, rhs);
                    BinaryInst sub = new BinaryInst(Op.SUB, IntType.I32, lhs, mul);
                    bb.insertBefore(bin, mul);
                    bb.insertBefore(bin, sub);
                    fn.replaceAllUsesWith(bin, sub);
                    bin.removeFromParent();
                    changed = true;
                } else {
                    pendingRems.computeIfAbsent(key, k -> new ArrayList<>()).add(bin);
                }
            }
        }
        return changed;
    }
}
