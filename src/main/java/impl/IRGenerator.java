package impl;

import generated.Splc;
import impl.ir.IRBuilder;
import impl.ir.IRVerifier;
import impl.ir.LLVMEmitter;
import impl.ir.Module;
import impl.opt.PassManager;

/**
 * 编译器统一入口：解析树 -> 结构化 SSA IR -> 多 Pass 优化管线 -> IR 验证 -> LLVM 19 IR 文本输出。
 */
public class IRGenerator {
    public String generate(Splc.ProgramContext program) {
        Module module = new IRBuilder().build(program);
        PassManager.buildDefault().run(module);
        IRVerifier.verify(module);
        return LLVMEmitter.emit(module);
    }
}
