package impl.opt;

import impl.ir.Module;

/**
 * 所有编译优化 Pass 的统一接口。
 */
public interface IRPass {
    String name();

    /** 对整个模块执行优化，返回模块是否发生改变。 */
    boolean run(Module module);
}
