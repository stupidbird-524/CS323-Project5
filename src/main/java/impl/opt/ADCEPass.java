package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Module;
import impl.ir.Value;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.Queue;
import java.util.Set;

/**
 * 死代码消除 Pass（Mark-and-Sweep Dead Code Elimination）。
 *
 * 1. 优化动机：清除未使用的纯算术指令、冗余 load、死 alloca 以及自引用死循环中的 Phi 计算链，
 *    降低 clang -O0 生成的指令数与寄存器压力。
 * 2. 核心算法：以所有具备可观察副作用或控制流作用的指令（Store/MemSet/MemCpy/终结指令/非纯 Call）为根，
 *    沿数据依赖（operands）反向 BFS 标记活跃指令，随后统一扫除所有未被标记的指令。
 * 3. 正确性边界：所有控制流终结指令均作为根保留，因此不会误删可能无限循环的空循环（保持可观察停机语义）。
 * 4. 示例：无用变量在循环内执行 sum = sum + i，最终未输出也未返回 -> 整个循环加法链与 Phi 被一并清除。
 */
public final class ADCEPass implements IRPass {

    @Override
    public String name() {
        return "ADCE";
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

    public boolean runOnFunction(Function fn) {
        Set<Instruction> live = new HashSet<>();
        Queue<Instruction> worklist = new ArrayDeque<>();

        for (BasicBlock bb : fn.getBlocks()) {
            for (Instruction inst : bb.getInstructions()) {
                if (isRootLive(inst)) {
                    if (live.add(inst)) {
                        worklist.add(inst);
                    }
                }
            }
        }

        while (!worklist.isEmpty()) {
            Instruction inst = worklist.poll();
            for (Value op : inst.getOperands()) {
                if (op instanceof Instruction defInst && live.add(defInst)) {
                    worklist.add(defInst);
                }
            }
        }

        boolean changed = false;
        for (BasicBlock bb : fn.getBlocks()) {
            for (Instruction inst : new ArrayList<>(bb.getInstructions())) {
                if (!live.contains(inst)) {
                    bb.removeInst(inst);
                    changed = true;
                }
            }
        }
        return changed;
    }

    private static boolean isRootLive(Instruction inst) {
        return inst.isTerminator() || inst.hasSideEffects();
    }
}
