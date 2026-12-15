package impl.opt;

import impl.ir.IRVerifier;
import impl.ir.Module;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

/**
 * 统一优化管线调度器：按阶段组织并运行各 IRPass，支持通过系统属性开关特定 Pass（便于答辩对比与二分定位）。
 */
public final class PassManager {
    private final List<IRPass> passes = new ArrayList<>();
    private final boolean verifyEach = Boolean.getBoolean("spl.verifyEach");
    private final Set<String> disabledPasses = parseDisabled();

    private static Set<String> parseDisabled() {
        Set<String> set = new HashSet<>();
        String prop = System.getProperty("spl.disable", "");
        if (!prop.isBlank()) {
            for (String s : prop.split(",")) {
                set.add(s.trim());
            }
        }
        return set;
    }

    public void addPass(IRPass pass) {
        passes.add(pass);
    }

    public void run(Module module) {
        if (verifyEach) {
            IRVerifier.verify(module);
        }
        for (IRPass pass : passes) {
            if (disabledPasses.contains(pass.name())) {
                continue;
            }
            pass.run(module);
            if (verifyEach) {
                try {
                    IRVerifier.verify(module);
                } catch (RuntimeException e) {
                    throw new IllegalStateException("IRVerifier failed after pass " + pass.name() + ": " + e.getMessage(), e);
                }
            }
        }
    }

    public static PassManager buildDefault() {
        PassManager pm = new PassManager();
        // 阶段 1：早期规范化与标量 SSA
        pm.addPass(new CFGSimplifyPass());
        pm.addPass(new SROAPass());
        pm.addPass(new Mem2RegPass());
        pm.addPass(new SCCPPass());
        pm.addPass(new InstCombinePass());
        pm.addPass(new ADCEPass());
        pm.addPass(new CFGSimplifyPass());

        // 阶段 2：过程间优化（尾递归消除 + IPCP 常量传播 + 函数内联 + 死函数消除）
        pm.addPass(new TailRecursionPass());
        pm.addPass(new IPCPPass());
        pm.addPass(new InlinePass());
        pm.addPass(new IPCPPass());
        pm.addPass(new CFGSimplifyPass());
        pm.addPass(new SROAPass());
        pm.addPass(new Mem2RegPass());

        // 阶段 3：标量、内存、LICM、循环外提分支(在 IfConversion 前) 与无分支化不动点
        for (int r = 0; r < 2; r++) {
            pm.addPass(new SCCPPass());
            pm.addPass(new InstCombinePass());
            pm.addPass(new GVNPass());
            pm.addPass(new MemoryOptPass());
            pm.addPass(new SROAPass());
            pm.addPass(new Mem2RegPass());
            if (r == 0) pm.addPass(new LoopInterchangePass());
            pm.addPass(new LICMPass());
            pm.addPass(new Mem2RegPass());
            pm.addPass(new LoopUnswitchPass());
            pm.addPass(new IfConversionPass());
            pm.addPass(new CFGSimplifyPass());
            pm.addPass(new ADCEPass());
        }

        // 阶段 4：循环前廉价算术削弱、循环旋转、自适应展开与展开后地址复用
        pm.addPass(new StrengthReductionPass(true));
        pm.addPass(new InstCombinePass());
        pm.addPass(new GVNPass());
        pm.addPass(new ADCEPass());
        pm.addPass(new DivRemCombinePass());
        pm.addPass(new LICMPass.LoopRotatePass());
        pm.addPass(new CFGSimplifyPass());
        pm.addPass(new LICMPass.GuardedMemoryPass());
        pm.addPass(new LoopUnrollPass(!pm.disabledPasses.contains("LoopVectorize")));
        pm.addPass(new CFGSimplifyPass());
        pm.addPass(new GEPOffsetReusePass());
        pm.addPass(new SCCPPass());
        pm.addPass(new InstCombinePass());
        pm.addPass(new GVNPass());
        pm.addPass(new MemoryOptPass());
        pm.addPass(new ADCEPass());

        // 阶段 5：面向 -O0 后端的完整强度削弱与收尾清理
        pm.addPass(new DivRemCombinePass());
        pm.addPass(new StrengthReductionPass(false));
        pm.addPass(new InstCombinePass());
        pm.addPass(new GVNPass());
        pm.addPass(new ADCEPass());
        pm.addPass(new CFGSimplifyPass());
        return pm;
    }
}
