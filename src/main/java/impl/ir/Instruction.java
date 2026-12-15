package impl.ir;

import impl.ir.Type.IntType;
import impl.ir.Type.PtrType;
import impl.ir.Type.VectorType;
import impl.ir.Type.VoidType;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.StringJoiner;

/**
 * SSA IR 指令基类与所有具体指令节点。
 * 所有数据操作数统一存放在 operands 列表中，便于 Def-Use 遍历、操作数替换与指令克隆。
 */
public abstract class Instruction extends Value {
    protected BasicBlock parent;
    protected final List<Value> operands = new ArrayList<>();

    protected Instruction(Type type) {
        super(type, "");
    }

    public BasicBlock getParent() {
        return parent;
    }

    public void setParent(BasicBlock parent) {
        this.parent = parent;
    }

    public List<Value> getOperands() {
        return Collections.unmodifiableList(operands);
    }

    public Value getOperand(int index) {
        return operands.get(index);
    }

    public void setOperand(int index, Value value) {
        operands.set(index, value);
    }

    public int getNumOperands() {
        return operands.size();
    }

    public void replaceOperand(Value oldVal, Value newVal) {
        for (int i = 0; i < operands.size(); i++) {
            if (operands.get(i).equals(oldVal)) {
                operands.set(i, newVal);
            }
        }
    }

    public boolean isTerminator() {
        return false;
    }

    public boolean hasSideEffects() {
        return false;
    }

    public boolean isPure() {
        return !isTerminator() && !hasSideEffects()
                && !(this instanceof AllocaInst)
                && !(this instanceof LoadInst)
                && !(this instanceof PhiInst)
                && !(this instanceof CallInst);
    }

    @Override
    public String ir() {
        return name;
    }

    /** 生成不含赋值左侧 "%name = " 的指令文本（或无返回值指令的完整文本）。 */
    public abstract String emitRhs();

    /** 克隆当前指令并用 valMap / blockMap 重映射操作数与基本块引用。 */
    public abstract Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap);

    protected static Value remap(Value v, Map<Value, Value> valMap) {
        if (v == null || valMap == null) return v;
        return valMap.getOrDefault(v, v);
    }

    protected static BasicBlock remapBlock(BasicBlock bb, Map<BasicBlock, BasicBlock> blockMap) {
        if (bb == null || blockMap == null) return bb;
        return blockMap.getOrDefault(bb, bb);
    }

    public void removeFromParent() {
        if (parent != null) {
            parent.removeInst(this);
        }
    }

    // ==================== 具体指令定义 ====================

    public static final class AllocaInst extends Instruction {
        private final Type allocatedType;

        public AllocaInst(Type allocatedType) {
            super(PtrType.PTR);
            this.allocatedType = allocatedType;
        }

        public Type getAllocatedType() {
            return allocatedType;
        }

        @Override
        public String emitRhs() {
            return "alloca " + allocatedType.llvm();
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new AllocaInst(allocatedType);
        }
    }

    public static final class LoadInst extends Instruction {
        private final Type loadType;

        public LoadInst(Type loadType, Value ptr) {
            super(loadType);
            this.loadType = loadType;
            operands.add(ptr);
        }

        public Type getLoadType() {
            return loadType;
        }

        public Value getPtr() {
            return operands.get(0);
        }

        @Override
        public String emitRhs() {
            return "load " + loadType.llvm() + ", " + getPtr().typed()
                    + (loadType == VectorType.I32X4 ? ", align 4" : "");
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new LoadInst(loadType, remap(getPtr(), valMap));
        }
    }

    public static final class StoreInst extends Instruction {
        public StoreInst(Value val, Value ptr) {
            super(VoidType.VOID);
            operands.add(val);
            operands.add(ptr);
        }

        public Value getVal() {
            return operands.get(0);
        }

        public Value getPtr() {
            return operands.get(1);
        }

        @Override
        public boolean hasSideEffects() {
            return true;
        }

        @Override
        public String emitRhs() {
            return "store " + getVal().typed() + ", " + getPtr().typed()
                    + (getVal().getType() == VectorType.I32X4 ? ", align 4" : "");
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new StoreInst(remap(getVal(), valMap), remap(getPtr(), valMap));
        }
    }

    public static final class GetElementPtrInst extends Instruction {
        private final Type sourceType;
        private final Type resultPointeeType;

        public GetElementPtrInst(Type sourceType, Type resultPointeeType, Value basePtr, List<Value> indices) {
            super(PtrType.PTR);
            this.sourceType = sourceType;
            this.resultPointeeType = resultPointeeType;
            operands.add(basePtr);
            operands.addAll(indices);
        }

        public Type getSourceType() {
            return sourceType;
        }

        public Type getResultPointeeType() {
            return resultPointeeType;
        }

        public Value getBasePtr() {
            return operands.get(0);
        }

        public int getNumIndices() {
            return operands.size() - 1;
        }

        public Value getIndex(int i) {
            return operands.get(1 + i);
        }

        @Override
        public String emitRhs() {
            StringBuilder sb = new StringBuilder();
            sb.append("getelementptr ").append(sourceType.llvm()).append(", ").append(operands.get(0).typed());
            for (int i = 1; i < operands.size(); i++) {
                sb.append(", ").append(operands.get(i).typed());
            }
            return sb.toString();
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            List<Value> newIndices = new ArrayList<>(operands.size() - 1);
            for (int i = 1; i < operands.size(); i++) {
                newIndices.add(remap(operands.get(i), valMap));
            }
            return new GetElementPtrInst(sourceType, resultPointeeType, remap(getBasePtr(), valMap), newIndices);
        }
    }

    public static final class BinaryInst extends Instruction {
        public enum Op {
            ADD("add", true, true),
            SUB("sub", false, false),
            MUL("mul", true, true),
            SDIV("sdiv", false, false),
            SREM("srem", false, false),
            SHL("shl", false, false),
            ASHR("ashr", false, false),
            LSHR("lshr", false, false),
            AND("and", true, true),
            OR("or", true, true),
            XOR("xor", true, true);

            private final String llvmName;
            private final boolean commutative;
            private final boolean associative;

            Op(String llvmName, boolean commutative, boolean associative) {
                this.llvmName = llvmName;
                this.commutative = commutative;
                this.associative = associative;
            }

            public String llvm() {
                return llvmName;
            }

            public boolean isCommutative() {
                return commutative;
            }

            public boolean isAssociative() {
                return associative;
            }

            public boolean mayTrap() {
                return this == SDIV || this == SREM;
            }
        }

        private final Op op;

        public BinaryInst(Op op, Type type, Value lhs, Value rhs) {
            super(type);
            this.op = op;
            operands.add(lhs);
            operands.add(rhs);
        }

        public Op getOp() {
            return op;
        }

        public Value getLhs() {
            return operands.get(0);
        }

        public Value getRhs() {
            return operands.get(1);
        }

        @Override
        public String emitRhs() {
            return op.llvm() + " " + operands.get(0).typed() + ", " + operands.get(1).ir();
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new BinaryInst(op, type, remap(getLhs(), valMap), remap(getRhs(), valMap));
        }
    }

    public static final class ICmpInst extends Instruction {
        public enum Pred {
            EQ("eq"), NE("ne"),
            SLT("slt"), SLE("sle"), SGT("sgt"), SGE("sge"),
            ULT("ult"), ULE("ule"), UGT("ugt"), UGE("uge");

            private final String llvmName;

            Pred(String llvmName) {
                this.llvmName = llvmName;
            }

            public String llvm() {
                return llvmName;
            }

            public Pred invert() {
                return switch (this) {
                    case EQ -> NE;
                    case NE -> EQ;
                    case SLT -> SGE;
                    case SLE -> SGT;
                    case SGT -> SLE;
                    case SGE -> SLT;
                    case ULT -> UGE;
                    case ULE -> UGT;
                    case UGT -> ULE;
                    case UGE -> ULT;
                };
            }

            public Pred swap() {
                return switch (this) {
                    case EQ -> EQ;
                    case NE -> NE;
                    case SLT -> SGT;
                    case SLE -> SGE;
                    case SGT -> SLT;
                    case SGE -> SLE;
                    case ULT -> UGT;
                    case ULE -> UGE;
                    case UGT -> ULT;
                    case UGE -> ULE;
                };
            }
        }

        private final Pred pred;

        public ICmpInst(Pred pred, Value lhs, Value rhs) {
            super(lhs.getType() == VectorType.I32X4 ? VectorType.I1X4 : IntType.I1);
            this.pred = pred;
            operands.add(lhs);
            operands.add(rhs);
        }

        public Pred getPred() {
            return pred;
        }

        public Value getLhs() {
            return operands.get(0);
        }

        public Value getRhs() {
            return operands.get(1);
        }

        @Override
        public String emitRhs() {
            return "icmp " + pred.llvm() + " " + operands.get(0).typed() + ", " + operands.get(1).ir();
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new ICmpInst(pred, remap(getLhs(), valMap), remap(getRhs(), valMap));
        }
    }

    public static final class CastInst extends Instruction {
        public enum Op {
            ZEXT("zext"),
            SEXT("sext"),
            TRUNC("trunc");

            private final String llvmName;

            Op(String llvmName) {
                this.llvmName = llvmName;
            }

            public String llvm() {
                return llvmName;
            }
        }

        private final Op op;

        public CastInst(Op op, Type targetType, Value src) {
            super(targetType);
            this.op = op;
            operands.add(src);
        }

        public Op getOp() {
            return op;
        }

        public Value getSrc() {
            return operands.get(0);
        }

        @Override
        public String emitRhs() {
            return op.llvm() + " " + operands.get(0).typed() + " to " + type.llvm();
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new CastInst(op, type, remap(getSrc(), valMap));
        }
    }

    public static final class SelectInst extends Instruction {
        public SelectInst(Value cond, Value trueVal, Value falseVal) {
            super(trueVal.getType());
            operands.add(cond);
            operands.add(trueVal);
            operands.add(falseVal);
        }

        public Value getCond() {
            return operands.get(0);
        }

        public Value getTrueVal() {
            return operands.get(1);
        }

        public Value getFalseVal() {
            return operands.get(2);
        }

        @Override
        public String emitRhs() {
            return "select " + operands.get(0).typed() + ", "
                    + operands.get(1).typed() + ", " + operands.get(2).typed();
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new SelectInst(remap(getCond(), valMap), remap(getTrueVal(), valMap), remap(getFalseVal(), valMap));
        }
    }

    public static final class InsertElementInst extends Instruction {
        public InsertElementInst(Value vector, Value element, int index) {
            super(vector.getType());
            operands.add(vector);
            operands.add(element);
            operands.add(Constant.ConstInt.i32(index));
        }

        @Override
        public String emitRhs() {
            return "insertelement " + getOperand(0).typed() + ", " + getOperand(1).typed() + ", " + getOperand(2).typed();
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new InsertElementInst(remap(getOperand(0), valMap), remap(getOperand(1), valMap),
                    ((Constant.ConstInt) getOperand(2)).getI32());
        }
    }

    public static final class ShuffleInst extends Instruction {
        public ShuffleInst(Value vector, Constant.IntVector mask) {
            super(vector.getType());
            operands.add(vector);
            operands.add(mask);
        }

        @Override
        public String emitRhs() {
            return "shufflevector " + getOperand(0).typed() + ", " + type.llvm() + " poison, " + getOperand(1).typed();
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new ShuffleInst(remap(getOperand(0), valMap), (Constant.IntVector) getOperand(1));
        }
    }

    public static final class ExtractElementInst extends Instruction {
        public ExtractElementInst(Value vector, int index) {
            super(IntType.I32);
            operands.add(vector);
            operands.add(Constant.ConstInt.i32(index));
        }

        @Override
        public String emitRhs() {
            return "extractelement " + getOperand(0).typed() + ", " + getOperand(1).typed();
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new ExtractElementInst(remap(getOperand(0), valMap), ((Constant.ConstInt) getOperand(1)).getI32());
        }
    }

    public static final class ExtractValueInst extends Instruction {
        private final List<Integer> indices;

        public ExtractValueInst(Type fieldType, Value agg, List<Integer> indices) {
            super(fieldType);
            this.indices = List.copyOf(indices);
            operands.add(agg);
        }

        public Value getAgg() {
            return operands.get(0);
        }

        public List<Integer> getIndices() {
            return indices;
        }

        @Override
        public String emitRhs() {
            StringBuilder sb = new StringBuilder();
            sb.append("extractvalue ").append(operands.get(0).typed());
            for (int idx : indices) {
                sb.append(", ").append(idx);
            }
            return sb.toString();
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new ExtractValueInst(type, remap(getAgg(), valMap), indices);
        }
    }

    public static final class InsertValueInst extends Instruction {
        private final List<Integer> indices;

        public InsertValueInst(Value agg, Value val, List<Integer> indices) {
            super(agg.getType());
            this.indices = List.copyOf(indices);
            operands.add(agg);
            operands.add(val);
        }

        public Value getAgg() {
            return operands.get(0);
        }

        public Value getVal() {
            return operands.get(1);
        }

        public List<Integer> getIndices() {
            return indices;
        }

        @Override
        public String emitRhs() {
            StringBuilder sb = new StringBuilder();
            sb.append("insertvalue ").append(operands.get(0).typed()).append(", ").append(operands.get(1).typed());
            for (int idx : indices) {
                sb.append(", ").append(idx);
            }
            return sb.toString();
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new InsertValueInst(remap(getAgg(), valMap), remap(getVal(), valMap), indices);
        }
    }

    public static final class PhiInst extends Instruction {
        private final List<BasicBlock> incomingBlocks = new ArrayList<>();

        public PhiInst(Type type) {
            super(type);
        }

        public List<BasicBlock> getIncomingBlocks() {
            return Collections.unmodifiableList(incomingBlocks);
        }

        public int getNumIncoming() {
            return incomingBlocks.size();
        }

        public BasicBlock getIncomingBlock(int idx) {
            return incomingBlocks.get(idx);
        }

        public Value getIncomingValue(int idx) {
            return operands.get(idx);
        }

        public Value getIncomingValueForBlock(BasicBlock bb) {
            for (int i = 0; i < incomingBlocks.size(); i++) {
                if (incomingBlocks.get(i) == bb) {
                    return operands.get(i);
                }
            }
            return null;
        }

        public void addIncoming(BasicBlock bb, Value val) {
            incomingBlocks.add(bb);
            operands.add(val);
        }

        public void removeIncoming(BasicBlock bb) {
            for (int i = incomingBlocks.size() - 1; i >= 0; i--) {
                if (incomingBlocks.get(i) == bb) {
                    incomingBlocks.remove(i);
                    operands.remove(i);
                }
            }
        }

        public void replaceIncomingBlock(BasicBlock oldB, BasicBlock newB) {
            for (int i = 0; i < incomingBlocks.size(); i++) {
                if (incomingBlocks.get(i) == oldB) {
                    incomingBlocks.set(i, newB);
                }
            }
        }

        public void setIncomingValue(int idx, Value val) {
            operands.set(idx, val);
        }

        @Override
        public String emitRhs() {
            StringJoiner sj = new StringJoiner(", ");
            for (int i = 0; i < incomingBlocks.size(); i++) {
                sj.add("[ " + operands.get(i).ir() + ", %" + incomingBlocks.get(i).getName() + " ]");
            }
            return "phi " + type.llvm() + " " + sj;
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            PhiInst copy = new PhiInst(type);
            for (int i = 0; i < incomingBlocks.size(); i++) {
                copy.addIncoming(remapBlock(incomingBlocks.get(i), blockMap), remap(operands.get(i), valMap));
            }
            return copy;
        }
    }

    public static final class CallInst extends Instruction {
        private Function callee;

        public CallInst(Function callee, List<Value> args) {
            super(callee.getReturnType());
            this.callee = callee;
            operands.addAll(args);
        }

        public Function getCallee() {
            return callee;
        }

        public void setCallee(Function callee) {
            this.callee = callee;
        }

        public int getNumArgs() {
            return operands.size();
        }

        public Value getArg(int idx) {
            return operands.get(idx);
        }

        @Override
        public boolean hasSideEffects() {
            // 仅将已知纯运算 @__spl_pow 视作无副作用（仍需保留所有其余函数或交由别名/副作用分析判定）
            return !"__spl_pow".equals(callee.getName());
        }

        @Override
        public String emitRhs() {
            StringJoiner sj = new StringJoiner(", ");
            for (Value arg : operands) {
                sj.add(arg.typed());
            }
            return "call " + callee.getReturnType().llvm() + " " + callee.getSymbol() + "(" + sj + ")";
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            List<Value> newArgs = new ArrayList<>(operands.size());
            for (Value arg : operands) {
                newArgs.add(remap(arg, valMap));
            }
            return new CallInst(callee, newArgs);
        }
    }

    public static final class MemSetInst extends Instruction {
        public MemSetInst(Value destPtr, Value byteVal, Value lenI64) {
            super(VoidType.VOID);
            operands.add(destPtr);
            operands.add(byteVal);
            operands.add(lenI64);
        }

        public Value getDestPtr() {
            return operands.get(0);
        }

        public Value getByteVal() {
            return operands.get(1);
        }

        public Value getLen() {
            return operands.get(2);
        }

        @Override
        public boolean hasSideEffects() {
            return true;
        }

        @Override
        public String emitRhs() {
            return "call void @llvm.memset.p0.i64(" + operands.get(0).typed() + ", "
                    + operands.get(1).typed() + ", " + operands.get(2).typed() + ", i1 false)";
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new MemSetInst(remap(getDestPtr(), valMap), remap(getByteVal(), valMap), remap(getLen(), valMap));
        }
    }

    public static final class MemCpyInst extends Instruction {
        public MemCpyInst(Value destPtr, Value srcPtr, Value lenI64) {
            super(VoidType.VOID);
            operands.add(destPtr);
            operands.add(srcPtr);
            operands.add(lenI64);
        }

        public Value getDestPtr() {
            return operands.get(0);
        }

        public Value getSrcPtr() {
            return operands.get(1);
        }

        public Value getLen() {
            return operands.get(2);
        }

        @Override
        public boolean hasSideEffects() {
            return true;
        }

        @Override
        public String emitRhs() {
            return "call void @llvm.memcpy.p0.i64(" + operands.get(0).typed() + ", "
                    + operands.get(1).typed() + ", " + operands.get(2).typed() + ", i1 false)";
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new MemCpyInst(remap(getDestPtr(), valMap), remap(getSrcPtr(), valMap), remap(getLen(), valMap));
        }
    }

    // ==================== 终结指令 ====================

    public static abstract class TerminatorInst extends Instruction {
        protected TerminatorInst() {
            super(VoidType.VOID);
        }

        @Override
        public boolean isTerminator() {
            return true;
        }

        @Override
        public boolean hasSideEffects() {
            return true;
        }

        public abstract List<BasicBlock> getSuccessors();

        public abstract void replaceSuccessor(BasicBlock oldTarget, BasicBlock newTarget);
    }

    public static final class BrInst extends TerminatorInst {
        private BasicBlock target;

        public BrInst(BasicBlock target) {
            this.target = target;
        }

        public BasicBlock getTarget() {
            return target;
        }

        public void setTarget(BasicBlock target) {
            this.target = target;
        }

        @Override
        public List<BasicBlock> getSuccessors() {
            return List.of(target);
        }

        @Override
        public void replaceSuccessor(BasicBlock oldTarget, BasicBlock newTarget) {
            if (target == oldTarget) {
                target = newTarget;
            }
        }

        @Override
        public String emitRhs() {
            return "br label %" + target.getName();
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new BrInst(remapBlock(target, blockMap));
        }
    }

    public static final class CondBrInst extends TerminatorInst {
        private BasicBlock trueTarget;
        private BasicBlock falseTarget;

        public CondBrInst(Value cond, BasicBlock trueTarget, BasicBlock falseTarget) {
            operands.add(cond);
            this.trueTarget = trueTarget;
            this.falseTarget = falseTarget;
        }

        public Value getCond() {
            return operands.get(0);
        }

        public BasicBlock getTrueTarget() {
            return trueTarget;
        }

        public void setTrueTarget(BasicBlock trueTarget) {
            this.trueTarget = trueTarget;
        }

        public BasicBlock getFalseTarget() {
            return falseTarget;
        }

        public void setFalseTarget(BasicBlock falseTarget) {
            this.falseTarget = falseTarget;
        }

        @Override
        public List<BasicBlock> getSuccessors() {
            if (trueTarget == falseTarget) {
                return List.of(trueTarget);
            }
            return List.of(trueTarget, falseTarget);
        }

        @Override
        public void replaceSuccessor(BasicBlock oldTarget, BasicBlock newTarget) {
            if (trueTarget == oldTarget) {
                trueTarget = newTarget;
            }
            if (falseTarget == oldTarget) {
                falseTarget = newTarget;
            }
        }

        @Override
        public String emitRhs() {
            return "br " + operands.get(0).typed()
                    + ", label %" + trueTarget.getName()
                    + ", label %" + falseTarget.getName();
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new CondBrInst(remap(getCond(), valMap),
                    remapBlock(trueTarget, blockMap),
                    remapBlock(falseTarget, blockMap));
        }
    }

    public static final class RetInst extends TerminatorInst {
        public RetInst(Value value) {
            if (value != null) {
                operands.add(value);
            }
        }

        public Value getReturnValue() {
            return operands.isEmpty() ? null : operands.get(0);
        }

        @Override
        public List<BasicBlock> getSuccessors() {
            return List.of();
        }

        @Override
        public void replaceSuccessor(BasicBlock oldTarget, BasicBlock newTarget) {
            // 无后继
        }

        @Override
        public String emitRhs() {
            return operands.isEmpty() ? "ret void" : "ret " + operands.get(0).typed();
        }

        @Override
        public Instruction cloneWithRemap(Map<Value, Value> valMap, Map<BasicBlock, BasicBlock> blockMap) {
            return new RetInst(operands.isEmpty() ? null : remap(operands.get(0), valMap));
        }
    }
}
