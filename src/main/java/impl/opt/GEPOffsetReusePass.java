package impl.opt;

import impl.analysis.ValueRangeAnalysis;
import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.BinaryInst;
import impl.ir.Instruction.BinaryInst.Op;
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
 * 1. 优化动机：循环展开后，a[iv]、a[iv+1]、a[iv+2]、a[iv+3] 会各自生成独立的完整 GEP
 *    以及多余的 iv+k 加法和 movslq 符号扩展。复用首个元素地址 %p0 并派生 gep elemType, ptr %p0, i32 k，
 *    可同时省去多条 i32 加法与 64 位扩展。
 * 2. 核心算法：在基本块内按序匹配尾下标为 (baseIdx + k) (1 <= k <= 16) 的 GEP，
 *    若同块内已有相同基指针与前导下标的 GEP(%p0, baseIdx) 且索引无 32 位回绕，
 *    将后继 GEP 改写为 getelementptr elemType, ptr %p0, i32 k（前提为前一维数组步长固定）。
 * 3. 正确性边界：严格验证 baseIdx 与 baseIdx + k 不会在 32 位有符号整数下溢出回绕：
 *    - 若 ValueRangeAnalysis 证明 baseIdx >= 0 且 baseIdx + k >= 0，因 0 < k <= 16，数学上必不溢出；
 *    - 或当 baseIdx 为展开主循环的递增归纳 Phi（受 iv + F < mainEnd 保护）且 1 <= k < F 时必不回绕。
 *    绝不盲目添加 inbounds 或 noalias。
 * 4. 示例：p0 = gep [N x i32], @a, 0, iv; p1 = gep [N x i32], @a, 0, iv+1
 *    -> p1 = gep i32, ptr p0, i32 1。
 */
public final class GEPOffsetReusePass implements IRPass {

    private record GepPatternKey(Value basePtr, Type sourceType, Type elemType, List<Value> prefixIndices, Value tailIdx) {}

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
        boolean changed = false;

        for (BasicBlock bb : fn.getBlocks()) {
            changed |= runOnBlock(fn, bb, vra);
        }
        return changed;
    }

    private boolean runOnBlock(Function fn, BasicBlock bb, ValueRangeAnalysis vra) {
        // 检查当前块是否为经 2x/4x/8x 展开后的单块受保护主循环，记录其主归纳变量与展开因子
        PhiInst unrolledIv = null;
        int unrollStride = 0;
        if (bb.getTerminator() instanceof CondBrInst cbr && cbr.getTrueTarget() == bb
                && cbr.getCond() instanceof ICmpInst cmp && cmp.getPred() == Pred.SLT
                && cmp.getLhs() instanceof BinaryInst stepBin && stepBin.getOp() == Op.ADD
                && stepBin.getRhs() instanceof ConstInt sc
                && stepBin.getLhs() instanceof PhiInst phi && phi.getParent() == bb
                && phi.getIncomingValueForBlock(bb) == stepBin) {
            int s = sc.getI32();
            if (s >= 2 && s <= 8) {
                unrolledIv = phi;
                unrollStride = s;
            }
        }

        boolean changed = false;
        Map<GepPatternKey, GetElementPtrInst> seenBaseGeps = new HashMap<>();

        for (Instruction inst : new ArrayList<>(bb.getInstructions())) {
            if (!(inst instanceof GetElementPtrInst gep)) continue;
            if (gep.getNumIndices() < 2) continue;

            // 尾下标必须是针对数组的线性索引（即前一级点类型为 ArrayType，或本 GEP 至少 2 维以数组收尾）
            Type elemType = gep.getResultPointeeType();
            if (!isLastIndexArrayElement(gep)) continue;

            int lastIdxPos = gep.getNumIndices() - 1;
            Value tailIdx = gep.getIndex(lastIdxPos);
            List<Value> prefix = new ArrayList<>(lastIdxPos);
            for (int i = 0; i < lastIdxPos; i++) {
                prefix.add(gep.getIndex(i));
            }

            if (tailIdx instanceof BinaryInst add && add.getOp() == Op.ADD
                    && add.getRhs() instanceof ConstInt ck) {
                int k = ck.getI32();
                if (k >= 1 && k <= 16) {
                    Value baseIdx = add.getLhs();
                    GepPatternKey lookupKey = new GepPatternKey(
                            gep.getBasePtr(), gep.getSourceType(), elemType, prefix, baseIdx);
                    GetElementPtrInst baseGep = seenBaseGeps.get(lookupKey);
                    if (baseGep != null && isNoSignedWrapAdd(baseIdx, add, k, vra, unrolledIv, unrollStride)) {
                        GetElementPtrInst offsetGep = new GetElementPtrInst(
                                elemType, elemType, baseGep, List.of(ConstInt.i32(k)));
                        bb.insertBefore(gep, offsetGep);
                        fn.replaceAllUsesWith(gep, offsetGep);
                        gep.removeFromParent();
                        changed = true;
                        continue;
                    }
                }
            }

            GepPatternKey selfKey = new GepPatternKey(
                    gep.getBasePtr(), gep.getSourceType(), elemType, prefix, tailIdx);
            seenBaseGeps.putIfAbsent(selfKey, gep);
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

    private static boolean isNoSignedWrapAdd(Value baseIdx, BinaryInst addInst, int k,
                                             ValueRangeAnalysis vra, PhiInst unrolledIv, int unrollStride) {
        if (vra.isNonNegative(baseIdx) && vra.isNonNegative(addInst)) {
            return true;
        }
        return unrolledIv != null && baseIdx == unrolledIv && k < unrollStride;
    }
}
