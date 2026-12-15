package impl.opt;

import impl.analysis.ValueRangeAnalysis;
import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.BinaryInst;
import impl.ir.Instruction.BinaryInst.Op;
import impl.ir.Instruction.CastInst;
import impl.ir.Instruction.CondBrInst;
import impl.ir.Instruction.GetElementPtrInst;
import impl.ir.Instruction.ICmpInst;
import impl.ir.Instruction.ICmpInst.Pred;
import impl.ir.Instruction.PhiInst;
import impl.ir.Module;
import impl.ir.Type;
import impl.ir.Type.ArrayType;
import impl.ir.Type.IntType;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/**
 * 展开后基址 + 常量偏移地址复用 Pass（GEP Base + Constant Offset Reuse）。
 *
 * 1. 优化动机：循环展开后，a[iv]、a[iv+1]、a[iv+2]... 或 a[iv+1]、a[iv+2]... 会各自生成完整 GEP
 *    以及多余的 iv+k 加法和 movslq 符号扩展。复用同锚点下首个已知不回绕元素地址 %p0 并派生
 *    gep elemType, ptr %p0, i32 (k - k0)，可省去多条 i32 加法与 64 位地址计算。
 * 2. 核心算法：在基本块内按序将尾下标拆解为 (anchor, k)（支持直接下标 k=0 与 anchor + k, 1 <= k <= 16），
 *    在同块同基指针与前导下标下复用此前记录的首个不回绕 GEP(%p0, k0)。
 * 3. 正确性边界：严格证明 [anchor + k0, anchor + k] 在 32 位有符号加法下绝不回绕：
 *    - 要么通过 ValueRangeAnalysis 证明 anchor >= 0 且 (k0 == 0 || add0 >= 0) 且 add1 >= 0；
 *    - 要么结合 LoopUnroll 生成的 preheader i64 行程边界守卫，证明 init <= iv + c <= mainEnd <= INT_MAX。
 *    绝不盲目添加 inbounds 或 noalias。
 * 4. 示例：p0 = gep [N x i32], @a, 0, iv+1; p1 = gep [N x i32], @a, 0, iv+2
 *    -> p1 = gep i32, ptr p0, i32 1。
 */
public final class GEPOffsetReusePass implements IRPass {

    private record GepPatternKey(Value basePtr, Type sourceType, Type elemType, List<Value> prefixIndices, Value anchor) {}
    private record AnchoredGep(GetElementPtrInst gep, int offset, BinaryInst offsetAdd) {}

    @Override
    public String name() {
        return "GEPOffsetReuse";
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
        ValueRangeAnalysis vra = new ValueRangeAnalysis(fn);
        Map<BasicBlock, List<BasicBlock>> preds = fn.computePredecessors();
        boolean changed = false;

        for (BasicBlock bb : fn.getBlocks()) {
            changed |= runOnBlock(fn, bb, preds, vra);
        }
        return changed;
    }

    private boolean runOnBlock(Function fn, BasicBlock bb, Map<BasicBlock, List<BasicBlock>> preds,
                               ValueRangeAnalysis vra) {
        // 识别由 LoopUnroll 产生且受 preheader i64 行程边界保护的单块主循环
        PhiInst unrolledIv = null;
        int unrollStride = 0;
        if (bb.getTerminator() instanceof CondBrInst cbr && cbr.getTrueTarget() == bb
                && cbr.getCond() instanceof ICmpInst cmp && cmp.getPred() == Pred.SLT
                && cmp.getLhs() instanceof BinaryInst stepBin && stepBin.getOp() == Op.ADD
                && stepBin.getRhs() instanceof ConstInt sc
                && stepBin.getLhs() instanceof PhiInst phi && phi.getParent() == bb
                && phi.getIncomingValueForBlock(bb) == stepBin) {
            int s = sc.getI32();
            if (s >= 2 && s <= 8 && hasSafeUnrollPreGuard(bb, phi, cmp.getRhs(), s, preds)) {
                unrolledIv = phi;
                unrollStride = s;
            }
        }

        boolean changed = false;
        Map<GepPatternKey, AnchoredGep> seenAnchored = new HashMap<>();
        Map<GepPatternKey, GetElementPtrInst> seenExact = new HashMap<>();

        for (Instruction inst : new ArrayList<>(bb.getInstructions())) {
            if (!(inst instanceof GetElementPtrInst gep)) continue;
            if (gep.getNumIndices() < 2) continue;

            // 尾下标必须是针对数组的线性索引（前一级点类型为 ArrayType）
            Type elemType = gep.getResultPointeeType();
            if (!isLastIndexArrayElement(gep)) continue;

            int lastIdxPos = gep.getNumIndices() - 1;
            Value tailIdx = gep.getIndex(lastIdxPos);
            List<Value> prefix = new ArrayList<>(lastIdxPos);
            for (int i = 0; i < lastIdxPos; i++) {
                prefix.add(gep.getIndex(i));
            }

            Value anchor = tailIdx;
            int offset = 0;
            BinaryInst offsetAdd = null;
            if (tailIdx instanceof BinaryInst add && add.getOp() == Op.ADD
                    && add.getRhs() instanceof ConstInt ck) {
                int k = ck.getI32();
                if (k >= 1 && k <= 16) {
                    anchor = add.getLhs();
                    offset = k;
                    offsetAdd = add;
                }
            }

            if (offset > 0) {
                // 优先直接复用精确基址 (tailIdx == anchor)
                GepPatternKey exactKey = new GepPatternKey(
                        gep.getBasePtr(), gep.getSourceType(), elemType, prefix, anchor);
                GetElementPtrInst exactBase = seenExact.get(exactKey);
                if (exactBase != null
                        && isRangeNoWrap(anchor, 0, null, offset, offsetAdd, vra, unrolledIv, unrollStride)) {
                    GetElementPtrInst offsetGep = new GetElementPtrInst(
                            elemType, elemType, exactBase, List.of(ConstInt.i32(offset)));
                    bb.insertBefore(gep, offsetGep);
                    fn.replaceAllUsesWith(gep, offsetGep);
                    gep.removeFromParent();
                    changed = true;
                    continue;
                }

                // 其次复用同锚点已出现的较小偏移 GEP，例如 a[iv+1] -> a[iv+2..iv+8]
                GepPatternKey anchorKey = new GepPatternKey(
                        gep.getBasePtr(), gep.getSourceType(), elemType, prefix, anchor);
                AnchoredGep baseEntry = seenAnchored.get(anchorKey);
                if (baseEntry != null && offset > baseEntry.offset()
                        && isRangeNoWrap(anchor, baseEntry.offset(), baseEntry.offsetAdd(),
                                offset, offsetAdd, vra, unrolledIv, unrollStride)) {
                    int delta = offset - baseEntry.offset();
                    GetElementPtrInst offsetGep = new GetElementPtrInst(
                            elemType, elemType, baseEntry.gep(), List.of(ConstInt.i32(delta)));
                    bb.insertBefore(gep, offsetGep);
                    fn.replaceAllUsesWith(gep, offsetGep);
                    gep.removeFromParent();
                    changed = true;
                    continue;
                }
            }

            GepPatternKey selfKey = new GepPatternKey(
                    gep.getBasePtr(), gep.getSourceType(), elemType, prefix, tailIdx);
            seenExact.putIfAbsent(selfKey, gep);

            GepPatternKey anchorKey = new GepPatternKey(
                    gep.getBasePtr(), gep.getSourceType(), elemType, prefix, anchor);
            seenAnchored.putIfAbsent(anchorKey, new AnchoredGep(gep, offset, offsetAdd));
        }
        return changed;
    }

    private static boolean isLastIndexArrayElement(GetElementPtrInst gep) {
        // 检查从 sourceType 经过前 numIndices-1 个下标后的类型是否为 ArrayType（保证尾下标以元素步长线性偏移）
        if (!(gep.getIndex(0) instanceof ConstInt c0 && c0.isZero())) {
            // 若是单维指针偏移 gep T, ptr, idx，且 sourceType == resultPointeeType
            return gep.getNumIndices() == 1 && gep.getSourceType().equals(gep.getResultPointeeType());
        }
        Type cur = gep.getSourceType();
        for (int i = 1; i < gep.getNumIndices() - 1; i++) {
            Value idx = gep.getIndex(i);
            if (cur instanceof ArrayType at) {
                cur = at.element();
            } else if (cur instanceof Type.StructType st && idx instanceof ConstInt ci
                    && ci.getI32() >= 0 && ci.getI32() < st.getFields().size()) {
                cur = st.fieldAt(ci.getI32()).type();
            } else {
                return false;
            }
        }
        return cur instanceof ArrayType;
    }

    private static boolean hasSafeUnrollPreGuard(BasicBlock bb, PhiInst iv, Value mainEnd, int stride,
                                                 Map<BasicBlock, List<BasicBlock>> preds) {
        BasicBlock pre = null;
        for (BasicBlock p : preds.getOrDefault(bb, List.of())) {
            if (p != bb) {
                if (pre != null) return false;
                pre = p;
            }
        }
        if (pre == null || !(pre.getTerminator() instanceof CondBrInst preCbr)
                || preCbr.getTrueTarget() != bb || preCbr.getFalseTarget() == bb) {
            return false;
        }
        Value init = iv.getIncomingValueForBlock(pre);
        if (init == null) return false;

        if (!(mainEnd instanceof CastInst trunc) || trunc.getOp() != CastInst.Op.TRUNC
                || trunc.getType() != IntType.I32) {
            return false;
        }
        if (!(trunc.getSrc() instanceof BinaryInst endAdd) || endAdd.getOp() != Op.ADD) return false;
        if (!(endAdd.getLhs() instanceof CastInst init64) || init64.getOp() != CastInst.Op.SEXT
                || init64.getSrc() != init) {
            return false;
        }
        if (!(endAdd.getRhs() instanceof BinaryInst maskBin) || maskBin.getOp() != Op.AND
                || !(maskBin.getRhs() instanceof ConstInt mc) || mc.getValue() != -(long) stride) {
            return false;
        }
        if (!(maskBin.getLhs() instanceof BinaryInst diff64) || diff64.getOp() != Op.SUB
                || diff64.getRhs() != init64) {
            return false;
        }

        boolean isSle = false;
        Value bound;
        Value effBound64 = diff64.getLhs();
        if (effBound64 instanceof CastInst b64 && b64.getOp() == CastInst.Op.SEXT) {
            bound = b64.getSrc();
        } else if (effBound64 instanceof BinaryInst bPlus1 && bPlus1.getOp() == Op.ADD
                && bPlus1.getRhs() instanceof ConstInt c1 && c1.getValue() == 1L
                && bPlus1.getLhs() instanceof CastInst b64 && b64.getOp() == CastInst.Op.SEXT) {
            bound = b64.getSrc();
            isSle = true;
        } else {
            return false;
        }

        Value guard = preCbr.getCond();
        Value hasMainVal = guard;
        boolean safeBound = !isSle || (bound instanceof ConstInt bc && bc.getI32() != Integer.MAX_VALUE);
        if (guard instanceof BinaryInst andGuard && andGuard.getOp() == Op.AND
                && andGuard.getRhs() instanceof ICmpInst neCmp && neCmp.getPred() == Pred.NE
                && neCmp.getLhs() == bound && neCmp.getRhs() instanceof ConstInt nc
                && nc.getI32() == Integer.MAX_VALUE) {
            hasMainVal = andGuard.getLhs();
            safeBound = true;
        }
        if (!safeBound) return false;

        return hasMainVal instanceof ICmpInst hasMain && hasMain.getPred() == Pred.SGE
                && hasMain.getLhs() == diff64
                && hasMain.getRhs() instanceof ConstInt sc && sc.getValue() == (long) stride;
    }

    private static boolean isRangeNoWrap(Value anchor, int baseOff, BinaryInst baseAdd,
                                         int targetOff, BinaryInst targetAdd,
                                         ValueRangeAnalysis vra, PhiInst unrolledIv, int unrollStride) {
        if (targetAdd != null && vra.isNonNegative(anchor) && vra.isNonNegative(targetAdd)
                && (baseOff == 0 || (baseAdd != null && vra.isNonNegative(baseAdd)))) {
            return true;
        }
        return unrolledIv != null && anchor == unrolledIv
                && baseOff >= 0 && targetOff <= unrollStride;
    }
}
