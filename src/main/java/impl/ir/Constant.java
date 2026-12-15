package impl.ir;

import impl.ir.Type.IntType;
import impl.ir.Type.PtrType;
import java.util.Objects;

/**
 * SSA IR 常量与全局符号、函数形参定义。
 */
public abstract class Constant extends Value {
    protected Constant(Type type, String name) {
        super(type, name);
    }

    public static final class ConstInt extends Constant {
        private final IntType intType;
        private final long value;

        private ConstInt(IntType intType, long rawValue) {
            super(intType, "");
            this.intType = intType;
            this.value = normalize(intType, rawValue);
        }

        private static long normalize(IntType intType, long raw) {
            return switch (intType) {
                case I1 -> raw & 1L;
                case I8 -> (byte) raw;
                case I32 -> (int) raw;
                case I64 -> raw;
            };
        }

        public static ConstInt of(IntType type, long value) {
            return new ConstInt(type, value);
        }

        public static ConstInt i1(boolean value) {
            return new ConstInt(IntType.I1, value ? 1L : 0L);
        }

        public static ConstInt i8(int value) {
            return new ConstInt(IntType.I8, value);
        }

        public static ConstInt i32(int value) {
            return new ConstInt(IntType.I32, value);
        }

        public static ConstInt i64(long value) {
            return new ConstInt(IntType.I64, value);
        }

        public IntType getIntType() {
            return intType;
        }

        public long getValue() {
            return value;
        }

        public int getI32() {
            return (int) value;
        }

        public boolean isZero() {
            return value == 0L;
        }

        public boolean isOne() {
            return value == 1L;
        }

        @Override
        public String ir() {
            if (intType == IntType.I1) {
                return value != 0L ? "true" : "false";
            }
            return Long.toString(value);
        }

        @Override
        public boolean equals(Object o) {
            if (this == o) return true;
            if (!(o instanceof ConstInt other)) return false;
            return intType == other.intType && value == other.value;
        }

        @Override
        public int hashCode() {
            return Objects.hash(intType, value);
        }
    }

    public static final class IntVector extends Constant {
        public IntVector(int a, int b, int c, int d) {
            super(Type.VectorType.I32X4, "<i32 " + a + ", i32 " + b + ", i32 " + c + ", i32 " + d + ">");
        }

        public static IntVector splat(int x) {
            return new IntVector(x, x, x, x);
        }

        @Override
        public String ir() {
            return name;
        }
    }

    public static final class ZeroInit extends Constant {
        public ZeroInit(Type type) {
            super(type, "");
        }

        public static Value of(Type type) {
            if (type instanceof IntType it) {
                return ConstInt.of(it, 0L);
            }
            return new ZeroInit(type);
        }

        @Override
        public String ir() {
            if (type instanceof IntType it) {
                return it == IntType.I1 ? "false" : "0";
            }
            if (type == PtrType.PTR) {
                return "null";
            }
            return "zeroinitializer";
        }

        @Override
        public boolean equals(Object o) {
            if (this == o) return true;
            if (!(o instanceof ZeroInit other)) return false;
            return type.equals(other.type);
        }

        @Override
        public int hashCode() {
            return Objects.hash(ZeroInit.class, type);
        }
    }

    public static final class UndefValue extends Constant {
        public UndefValue(Type type) {
            super(type, "undef");
        }

        @Override
        public String ir() {
            return "undef";
        }

        @Override
        public boolean equals(Object o) {
            if (this == o) return true;
            if (!(o instanceof UndefValue other)) return false;
            return type.equals(other.type);
        }

        @Override
        public int hashCode() {
            return Objects.hash(UndefValue.class, type);
        }
    }

    public static final class GlobalVar extends Constant {
        private final String splName;
        private final Type valueType;

        public GlobalVar(String splName, Type valueType) {
            super(PtrType.PTR, "@global." + splName);
            this.splName = splName;
            this.valueType = valueType;
        }

        public String getSplName() {
            return splName;
        }

        public Type getValueType() {
            return valueType;
        }

        @Override
        public String ir() {
            return name;
        }
    }

    public static final class Param extends Value {
        private final String splName;
        private final Type pointeeType; // 非空仅当 SPL 形参为数组类型（LLVM 层面传 ptr）
        private final int index;

        public Param(String splName, Type type, Type pointeeType, int index) {
            super(type, "%arg" + index);
            this.splName = splName;
            this.pointeeType = pointeeType;
            this.index = index;
        }

        public String getSplName() {
            return splName;
        }

        public Type getPointeeType() {
            return pointeeType;
        }

        public int getIndex() {
            return index;
        }

        @Override
        public String ir() {
            return name;
        }
    }
}
