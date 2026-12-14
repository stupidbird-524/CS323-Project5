package impl.ir;

import impl.ir.Constant.GlobalVar;
import impl.ir.Type.StructType;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

/**
 * SSA IR 模块，汇总全局结构体定义、全局变量与函数列表。
 */
public final class Module {
    private final List<StructType> structs = new ArrayList<>();
    private final Map<String, StructType> structMap = new LinkedHashMap<>();

    private final List<GlobalVar> globals = new ArrayList<>();
    private final Map<String, GlobalVar> globalMap = new LinkedHashMap<>();

    private final List<Function> functions = new ArrayList<>();
    private final Map<String, Function> functionMap = new LinkedHashMap<>();

    public void addStruct(StructType struct) {
        structs.add(struct);
        structMap.put(struct.getName(), struct);
    }

    public StructType getStruct(String name) {
        return structMap.get(name);
    }

    public List<StructType> getStructs() {
        return Collections.unmodifiableList(structs);
    }

    public void addGlobal(GlobalVar global) {
        globals.add(global);
        globalMap.put(global.getSplName(), global);
    }

    public void removeGlobal(GlobalVar global) {
        globals.remove(global);
        globalMap.remove(global.getSplName());
    }

    public GlobalVar getGlobal(String splName) {
        return globalMap.get(splName);
    }

    public List<GlobalVar> getGlobals() {
        return Collections.unmodifiableList(globals);
    }

    public void addFunction(Function fn) {
        functions.add(fn);
        functionMap.put(fn.getName(), fn);
    }

    public void removeFunction(Function fn) {
        functions.remove(fn);
        if (functionMap.get(fn.getName()) == fn) {
            functionMap.remove(fn.getName());
        }
    }

    public Function getFunction(String name) {
        return functionMap.get(name);
    }

    public List<Function> getFunctions() {
        return Collections.unmodifiableList(functions);
    }

    public List<Function> mutableFunctions() {
        return functions;
    }

    public int totalInstructionCount() {
        int sum = 0;
        for (Function f : functions) {
            if (!f.isDeclaration()) {
                sum += f.instructionCount();
            }
        }
        return sum;
    }
}
