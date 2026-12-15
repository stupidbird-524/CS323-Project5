package impl.ir;

import java.util.Collections;
import java.util.List;
import java.util.Objects;

/**
 * SPL 与 SSA IR 的类型系统。
 * 注意所有整数算术均为 32 位补码回绕语义；每个 SPL 类型的精确字节大小等于其标量 i32 个数 * 4。
 */
public sealed interface Type permits Type.VoidType, Type.IntType, Type.VectorType, Type.PtrType, Type.ArrayType, Type.StructType {

    String llvm();

    default String llvmParam() {
        return llvm();
    }

    long byteSize();

    long scalarIntCount();

    enum VoidType implements Type {
        VOID;

        @Override
        public String llvm() {
            return "void";
        }

        @Override
        public long byteSize() {
            return 0;
        }

        @Override
        public long scalarIntCount() {
            return 0;
        }
    }

    enum IntType implements Type {
        I1("i1", 1),
        I8("i8", 1),
        I32("i32", 4),
        I64("i64", 8);

        private final String llvmName;
        private final long bytes;

        IntType(String llvmName, long bytes) {
            this.llvmName = llvmName;
            this.bytes = bytes;
        }

        @Override
        public String llvm() {
            return llvmName;
        }

        @Override
        public long byteSize() {
            return bytes;
        }

        @Override
        public long scalarIntCount() {
            return this == I32 ? 1 : 0;
        }
    }

    /** 仅用于循环向量化，掩码不参与 SPL 内存布局。 */
    enum VectorType implements Type {
        I32X4, I1X4;

        @Override
        public String llvm() {
            return this == I32X4 ? "<4 x i32>" : "<4 x i1>";
        }

        @Override
        public long byteSize() {
            return this == I32X4 ? 16 : 1;
        }

        @Override
        public long scalarIntCount() {
            return this == I32X4 ? 4 : 0;
        }
    }

    enum PtrType implements Type {
        PTR;

        @Override
        public String llvm() {
            return "ptr";
        }

        @Override
        public long byteSize() {
            return 8;
        }

        @Override
        public long scalarIntCount() {
            return 0;
        }
    }

    record ArrayType(long length, Type element) implements Type {
        @Override
        public String llvm() {
            return "[" + length + " x " + element.llvm() + "]";
        }

        @Override
        public String llvmParam() {
            return "ptr";
        }

        @Override
        public long byteSize() {
            return length * element.byteSize();
        }

        @Override
        public long scalarIntCount() {
            return length * element.scalarIntCount();
        }
    }

    final class StructType implements Type {
        public record Field(int index, String name, Type type) {}

        private final String name;
        private final List<Field> fields;

        public StructType(String name, List<Field> fields) {
            this.name = Objects.requireNonNull(name);
            this.fields = List.copyOf(fields);
        }

        public String getName() {
            return name;
        }

        public List<Field> getFields() {
            return Collections.unmodifiableList(fields);
        }

        public Field fieldByName(String fieldName) {
            for (Field f : fields) {
                if (f.name().equals(fieldName)) {
                    return f;
                }
            }
            throw new IllegalArgumentException("Unknown field " + fieldName + " in struct " + name);
        }

        public Field fieldAt(int index) {
            return fields.get(index);
        }

        @Override
        public String llvm() {
            return "%struct." + name;
        }

        @Override
        public long byteSize() {
            long total = 0;
            for (Field f : fields) {
                total += f.type().byteSize();
            }
            return total;
        }

        @Override
        public long scalarIntCount() {
            long total = 0;
            for (Field f : fields) {
                total += f.type().scalarIntCount();
            }
            return total;
        }

        @Override
        public boolean equals(Object o) {
            if (this == o) return true;
            if (!(o instanceof StructType other)) return false;
            return name.equals(other.name);
        }

        @Override
        public int hashCode() {
            return name.hashCode();
        }
    }
}
