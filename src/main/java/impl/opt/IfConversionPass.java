package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.BinaryInst;
import impl.ir.Instruction.BrInst;
import impl.ir.Instruction.CondBrInst;
import impl.ir.Instruction.PhiInst;
import impl.ir.Module;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;

/**
 * 无分支化变换 Pass（If-Conversion to Select）。
 *
 * 1. 优化动机：在 clang -O0 下，短小分支不仅有预测失败惩罚，更会导致 RegAllocFast 在基本块出口
 *    将所有跨块 SSA 变量溢出到栈槽并在汇合块重载；转为单块 select 后彻底消灭分支与跨块溢出。
 * 2. 核心算法：识别菱形（head -> T/F -> merge）与三角形（head -> T -> merge 或 head -> F -> merge）模式，
 *    当分支块仅含少量纯无陷阱指令时，将指令上提至 head 并把 merge 中的 Phi 重写为 SelectInst。
 * 3. 正确性边界：严禁提升任何可能陷入异常或有内存/调用副作用的指令（绝不提升 sdiv/srem/load/store/call），
 *    从而确保类似 if (b != 0) x = a / b; 的守卫分支绝不会提前触发除零异常。
 * 4. 示例：if (a > b) m = a; else m = b; -> select i1 %cmp, i32 %a, i32 %b，三块融为一块。
 */
public final class IfConversionPass implements IRPass {
    private static final int MAX_BRANCH_INSTS = 4;

    @Override
    public String name() {
        return "IfConversion";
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
        boolean anyChanged = false;
        boolean changed;
        do {
            changed = false;
            Map<BasicBlock, List<BasicBlock>> preds = fn.computePredecessors();
            for (BasicBlock head : new ArrayList<>(fn.getBlocks())) {
                if (head.getParent() == null) continue;
                if (!(head.getTerminator() instanceof CondBrInst cbr)) continue;

                BasicBlock t = cbr.getTrueTarget();
                BasicBlock f = cbr.getFalseTarget();
                if (t == f) continue;

                // 1. 菱形：head -> (t, f) -> merge
                if (isSinglePredBrBlock(t, head, preds) && isSinglePredBrBlock(f, head, preds)) {
                    BasicBlock merge = ((BrInst) t.getTerminator()).getTarget();
                    if (((BrInst) f.getTerminator()).getTarget() == merge
                            && merge != head && merge != t && merge != f
                            && !preds.get(merge).contains(head)
                            && isSafeToHoist(t, MAX_BRANCH_INSTS)
                            && isSafeToHoist(f, MAX_BRANCH_INSTS)
                            && t.getInstructions().size() + f.getInstructions().size() - 2 <= 6) {
                        convertDiamond(fn, head, cbr, t, f, merge);
                        changed = true;
                        break;
                    }
                }

                // 2. 三角形 A：head -> t -> f（其中 f 就是 merge）
                if (isSinglePredBrBlock(t, head, preds)
                        && ((BrInst) t.getTerminator()).getTarget() == f
                        && t != head && f != head
                        && isSafeToHoist(t, MAX_BRANCH_INSTS)) {
                    convertTriangle(fn, head, cbr, t, f, true);
                    changed = true;
                    break;
                }

                // 3. 三角形 B：head -> f -> t（其中 t 就是 merge）
                if (isSinglePredBrBlock(f, head, preds)
                        && ((BrInst) f.getTerminator()).getTarget() == t
                        && f != head && t != head
                        && isSafeToHoist(f, MAX_BRANCH_INSTS)) {
                    convertTriangle(fn, head, cbr, f, t, false);
                    changed = true;
                    break;
                }
            }
            anyChanged |= changed;
        } while (changed);
        return anyChanged;
    }

    private static boolean isSinglePredBrBlock(BasicBlock bb, BasicBlock expectedPred,
                                               Map<BasicBlock, List<BasicBlock>> preds) {
        List<BasicBlock> p = preds.get(bb);
        if (p == null || p.size() != 1 || p.get(0) != expectedPred) return false;
        return bb.getTerminator() instanceof BrInst;
    }

    private static boolean isSafeToHoist(BasicBlock bb, int maxInsts) {
        List<Instruction> insts = bb.getInstructions();
        if (insts.size() - 1 > maxInsts) return false;
        for (int i = 0; i < insts.size() - 1; i++) {
            Instruction inst = insts.get(i);
            if (!inst.isPure()) return false;
            if (inst instanceof BinaryInst bin && bin.getOp().mayTrap()) return false;
        }
        return true;
    }

    private void convertDiamond(Function fn, BasicBlock head, CondBrInst cbr,
                                BasicBlock t, BasicBlock f, BasicBlock merge) {
        hoistNonTerminators(t, head, cbr);
        hoistNonTerminators(f, head, cbr);

        Value cond = cbr.getCond();
        for (PhiInst phi : merge.getPhis()) {
            Value vt = phi.getIncomingValueForBlock(t);
            Value vf = phi.getIncomingValueForBlock(f);
            phi.removeIncoming(t);
            phi.removeIncoming(f);
            if (vt.equals(vf)) {
                phi.addIncoming(head, vt);
            } else {
                Instruction.SelectInst sel = new Instruction.SelectInst(cond, vt, vf);
                head.insertBefore(cbr, sel);
                phi.addIncoming(head, sel);
            }
        }

        head.removeInst(cbr);
        head.addInst(new BrInst(merge));
        fn.mutableBlocks().remove(t);
        t.setParent(null);
        fn.mutableBlocks().remove(f);
        f.setParent(null);
    }

    private void convertTriangle(Function fn, BasicBlock head, CondBrInst cbr,
                                 BasicBlock side, BasicBlock merge, boolean sideIsTrue) {
        hoistNonTerminators(side, head, cbr);

        Value cond = cbr.getCond();
        for (PhiInst phi : merge.getPhis()) {
            Value vSide = phi.getIncomingValueForBlock(side);
            Value vHead = phi.getIncomingValueForBlock(head);
            phi.removeIncoming(side);
            phi.removeIncoming(head);
            Value vt = sideIsTrue ? vSide : vHead;
            Value vf = sideIsTrue ? vHead : vSide;
            if (vt.equals(vf)) {
                phi.addIncoming(head, vt);
            } else {
                Instruction.SelectInst sel = new Instruction.SelectInst(cond, vt, vf);
                head.insertBefore(cbr, sel);
                phi.addIncoming(head, sel);
            }
        }

        head.removeInst(cbr);
        head.addInst(new BrInst(merge));
        fn.mutableBlocks().remove(side);
        side.setParent(null);
    }

    private static void hoistNonTerminators(BasicBlock from, BasicBlock head, CondBrInst cbr) {
        List<Instruction> list = new ArrayList<>(from.getInstructions());
        for (int i = 0; i < list.size() - 1; i++) {
            Instruction inst = list.get(i);
            from.removeInst(inst);
            head.insertBefore(cbr, inst);
        }
    }
}
