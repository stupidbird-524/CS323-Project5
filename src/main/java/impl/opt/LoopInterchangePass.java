package impl.opt;

import impl.analysis.AliasAnalysis;
import impl.analysis.AliasAnalysis.AliasResult;
import impl.analysis.LoopInfo;
import impl.analysis.LoopInfo.Loop;
import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.BinaryInst;
import impl.ir.Instruction.BrInst;
import impl.ir.Instruction.CondBrInst;
import impl.ir.Instruction.GetElementPtrInst;
import impl.ir.Instruction.ICmpInst;
import impl.ir.Instruction.LoadInst;
import impl.ir.Instruction.PhiInst;
import impl.ir.Instruction.StoreInst;
import impl.ir.Module;
import impl.ir.Type.ArrayType;
import impl.ir.Type.IntType;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * 交换矩形完美嵌套中最内两层的遍历次序。每个外层下标独占一个输出元素，
 * 该元素的历次更新保持原序；其余数组只读。交换后最内层可连续访存。
 */
public final class LoopInterchangePass implements IRPass {
    @Override
    public String name() {
        return "LoopInterchange";
    }

    @Override
    public boolean run(Module module) {
        boolean changed = false;
        for (Function fn : module.getFunctions()) {
            if (fn.isDeclaration()) continue;
            for (Loop inner : new LoopInfo(fn).getLoopsInnermostFirst()) {
                if (!inner.isInnermost() || inner.getBody().size() != 2) continue;
                Loop outer = inner.getParent();
                if (outer == null || outer.getBody().size() != 4) continue;
                Map<Value, Set<Instruction>> uses = fn.buildUseMap();
                Axis i = axis(outer, outer, uses);
                Axis j = axis(inner, outer, uses);
                if (i == null || j == null || i.enter() != inner.getHeader() || j.enter() != j.latch()
                        || j.exit() != i.latch() || outer.getBody().contains(i.exit())
                        || i.latch().getInstructions().size() != 2) continue;
                if (!profitableAndLegal(fn, outer, i, j)) continue;

                // 对换迭代域和主体内的坐标，保留原 CFG、控制 Phi 及各自的步进。
                Value bound = i.test().getRhs();
                i.test().setOperand(1, j.test().getRhs());
                j.test().setOperand(1, bound);
                for (Instruction inst : j.latch().getInstructions()) {
                    if (inst == j.next()) continue;
                    for (int k = 0; k < inst.getNumOperands(); k++) {
                        Value op = inst.getOperand(k);
                        if (op == i.iv()) inst.setOperand(k, j.iv());
                        else if (op == j.iv()) inst.setOperand(k, i.iv());
                    }
                }
                changed = true;
            }
        }
        return changed;
    }

    private record Axis(PhiInst iv, BinaryInst next, ICmpInst test, BasicBlock enter,
                        BasicBlock exit, BasicBlock latch) {}

    private static Axis axis(Loop loop, Loop nest, Map<Value, Set<Instruction>> uses) {
        BasicBlock header = loop.getHeader();
        if (loop.getLatches().size() != 1 || header.getInstructions().size() != 3) return null;
        BasicBlock latch = loop.getLatches().get(0);
        if (!(latch.getTerminator() instanceof BrInst br) || br.getTarget() != header
                || !(header.getTerminator() instanceof CondBrInst branch)
                || !(branch.getCond() instanceof ICmpInst test) || test.getParent() != header
                || test.getPred() != ICmpInst.Pred.SLT || !invariant(test.getRhs(), nest)
                || !(test.getLhs() instanceof PhiInst iv) || iv.getParent() != header
                || iv.getType() != IntType.I32 || iv.getNumIncoming() != 2
                || !(iv.getIncomingValueForBlock(latch) instanceof BinaryInst next)
                || next.getParent() != latch || next.getOp() != BinaryInst.Op.ADD || next.getLhs() != iv
                || !(next.getRhs() instanceof ConstInt step && step.isOne())) return null;
        Value start = iv.getIncomingValue(iv.getIncomingBlock(0) == latch ? 1 : 0);
        if (!(start instanceof ConstInt c && c.isZero()) || uses.get(next).size() != 1
                || uses.get(test).size() != 1) return null;
        for (Instruction user : uses.get(iv)) {
            if (user != test && user != next && !nest.getBody().contains(user.getParent())) return null;
        }
        return new Axis(iv, next, test, branch.getTrueTarget(), branch.getFalseTarget(), latch);
    }

    private static boolean invariant(Value v, Loop nest) {
        return !(v instanceof Instruction d) || !nest.getBody().contains(d.getParent());
    }

    private static boolean profitableAndLegal(Function fn, Loop nest, Axis i, Axis j) {
        List<GetElementPtrInst> reads = new ArrayList<>();
        GetElementPtrInst write = null;
        for (Instruction inst : j.latch().getInstructions()) {
            if (inst instanceof LoadInst l && l.getPtr() instanceof GetElementPtrInst g) {
                if (l.getType() != IntType.I32 || g.getParent() != j.latch()) return false;
                reads.add(g);
            } else if (inst instanceof StoreInst s && s.getPtr() instanceof GetElementPtrInst g) {
                if (write != null || s.getVal().getType() != IntType.I32 || g.getParent() != j.latch()) return false;
                write = g;
            } else if (inst instanceof GetElementPtrInst g) {
                if (!invariant(g.getBasePtr(), nest) || g.getNumIndices() < 2
                        || !(g.getIndex(0) instanceof ConstInt zero && zero.isZero())) return false;
                var type = g.getSourceType();
                for (int k = 1; k < g.getNumIndices(); k++) {
                    if (!(type instanceof ArrayType a)) return false;
                    type = a.element();
                    Value idx = g.getIndex(k);
                    if (!invariant(idx, nest) && idx != i.iv() && idx != j.iv()) return false;
                }
                if (type != IntType.I32) return false;
            } else if (!(inst instanceof BrInst) && !(inst instanceof BinaryInst b && !b.getOp().mayTrap())) {
                return false;
            }
        }
        // 输出地址必须为 base[不变前缀][i]，每个 i 对应互不重叠的 i32。
        if (write == null || write.getIndex(write.getNumIndices() - 1) != i.iv()) return false;
        for (int k = 1; k < write.getNumIndices() - 1; k++) {
            if (!invariant(write.getIndex(k), nest)) return false;
        }
        AliasAnalysis aa = new AliasAnalysis(fn);
        boolean improvesStride = false;
        for (GetElementPtrInst read : reads) {
            if (read == write) continue;
            if (aa.alias(AliasAnalysis.underlyingObject(read), AliasAnalysis.underlyingObject(write))
                    != AliasResult.NO_ALIAS) return false;
            for (int k = 1; k < read.getNumIndices() - 1; k++) {
                if (read.getIndex(k) == i.iv()) return false;
                if (read.getIndex(k) == j.iv() && read.getIndex(read.getNumIndices() - 1) == i.iv()) {
                    improvesStride = true;
                }
            }
        }
        return improvesStride;
    }
}
