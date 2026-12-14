package impl.ir;

import impl.ir.Constant.GlobalVar;
import impl.ir.Constant.Param;
import impl.ir.Instruction.MemCpyInst;
import impl.ir.Instruction.MemSetInst;
import impl.ir.Type.StructType;
import impl.ir.Type.StructType.Field;
import impl.ir.Type.VoidType;
import java.util.StringJoiner;

/**
 * 将内存 SSA IR (Module) 序列化为符合 LLVM 19 规范的完整 IR 文本模块。
 */
public final class LLVMEmitter {

    private LLVMEmitter() {}

    public static String emit(Module module) {
        StringBuilder sb = new StringBuilder();
        boolean usesMemset = false;
        boolean usesMemcpy = false;

        for (Function fn : module.getFunctions()) {
            if (fn.isDeclaration()) continue;
            fn.assignUniqueNames();
            for (BasicBlock bb : fn.getBlocks()) {
                for (Instruction inst : bb.getInstructions()) {
                    if (inst instanceof MemSetInst) usesMemset = true;
                    if (inst instanceof MemCpyInst) usesMemcpy = true;
                }
            }
        }

        // 1. 外部声明（仅保留实际声明的外部函数与被使用到的 LLVM 内置函数）
        for (Function fn : module.getFunctions()) {
            if (!fn.isDeclaration()) continue;
            StringJoiner params = new StringJoiner(", ");
            for (Param p : fn.getParams()) {
                params.add(p.getType().llvm());
            }
            sb.append("declare ").append(fn.getReturnType().llvm()).append(' ')
                    .append(fn.getSymbol()).append('(').append(params).append(")\n");
        }
        if (usesMemset) {
            sb.append("declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)\n");
        }
        if (usesMemcpy) {
            sb.append("declare void @llvm.memcpy.p0.i64(ptr, ptr, i64, i1)\n");
        }
        sb.append('\n');

        // 2. 结构体类型定义
        for (StructType st : module.getStructs()) {
            StringJoiner fields = new StringJoiner(", ");
            for (Field f : st.getFields()) {
                fields.add(f.type().llvm());
            }
            sb.append(st.llvm()).append(" = type { ").append(fields).append(" }\n");
        }
        if (!module.getStructs().isEmpty()) {
            sb.append('\n');
        }

        // 3. 全局变量
        for (GlobalVar gv : module.getGlobals()) {
            sb.append(gv.ir()).append(" = internal global ")
                    .append(gv.getValueType().llvm()).append(" zeroinitializer\n");
        }
        if (!module.getGlobals().isEmpty()) {
            sb.append('\n');
        }

        // 4. 函数定义
        for (Function fn : module.getFunctions()) {
            if (fn.isDeclaration()) continue;
            String linkage = fn.isExternal() ? "" : "internal ";
            StringJoiner formals = new StringJoiner(", ");
            for (Param p : fn.getParams()) {
                formals.add(p.typed());
            }
            sb.append("define ").append(linkage).append(fn.getReturnType().llvm())
                    .append(' ').append(fn.getSymbol()).append('(').append(formals).append(") {\n");
            for (BasicBlock bb : fn.getBlocks()) {
                sb.append(bb.getName()).append(":\n");
                for (Instruction inst : bb.getInstructions()) {
                    sb.append("  ");
                    if (inst.getType() != VoidType.VOID) {
                        sb.append(inst.getName()).append(" = ");
                    }
                    sb.append(inst.emitRhs()).append('\n');
                }
            }
            sb.append("}\n\n");
        }
        return sb.toString();
    }
}
