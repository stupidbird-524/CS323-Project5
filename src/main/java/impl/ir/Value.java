package impl.ir;

import java.util.Objects;

/**
 * SSA IR 值基类：所有常量、全局变量、函数形参以及产生结果的指令均继承此类。
 */
public abstract class Value {
    protected final Type type;
    protected String name;

    protected Value(Type type, String name) {
        this.type = Objects.requireNonNull(type);
        this.name = name;
    }

    public Type getType() {
        return type;
    }

    public String getName() {
        return name;
    }

    public void setName(String name) {
        this.name = name;
    }

    /** 返回在 LLVM IR 指令中作为操作数引用的文本表示（不含类型）。 */
    public abstract String ir();

    /** 返回带类型的 LLVM 操作数文本，如 "i32 %v0" 或 "ptr @global.x"。 */
    public String typed() {
        return type.llvm() + " " + ir();
    }
}
