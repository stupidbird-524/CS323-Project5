package impl.ir;

import impl.ir.Constant.Param;
import impl.ir.Instruction.PhiInst;
import impl.ir.Type.VoidType;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * SSA IR 函数定义（或外部 runtime 函数声明），提供 CFG 前驱计算、Def-Use 查询与全局替换工具。
 */
public final class Function {
    private final String name;
    private final String symbol;
    private final boolean isDeclaration;
    private final boolean isExternal; // true 表示对外可见（如 @main0 或外部声明）
    private Type returnType;
    private final List<Param> params;
    private final List<BasicBlock> blocks = new ArrayList<>();

    public Function(String name, String symbol, boolean isDeclaration, boolean isExternal,
                    Type returnType, List<Param> params) {
        this.name = name;
        this.symbol = symbol;
        this.isDeclaration = isDeclaration;
        this.isExternal = isExternal;
        this.returnType = returnType;
        this.params = new ArrayList<>(params);
    }

    public String getName() {
        return name;
    }

    public String getSymbol() {
        return symbol;
    }

    public boolean isDeclaration() {
        return isDeclaration;
    }

    public boolean isExternal() {
        return isExternal;
    }

    public Type getReturnType() {
        return returnType;
    }

    public void setReturnType(Type returnType) {
        this.returnType = returnType;
    }

    public List<Param> getParams() {
        return Collections.unmodifiableList(params);
    }

    public List<BasicBlock> getBlocks() {
        return Collections.unmodifiableList(blocks);
    }

    public List<BasicBlock> mutableBlocks() {
        return blocks;
    }

    public BasicBlock entryBlock() {
        return blocks.isEmpty() ? null : blocks.get(0);
    }

    public void addBlock(BasicBlock bb) {
        bb.setParent(this);
        blocks.add(bb);
    }

    public void insertBlockAfter(BasicBlock anchor, BasicBlock bb) {
        int idx = blocks.indexOf(anchor);
        bb.setParent(this);
        if (idx < 0) {
            blocks.add(bb);
        } else {
            blocks.add(idx + 1, bb);
        }
    }

    public void insertBlockBefore(BasicBlock anchor, BasicBlock bb) {
        int idx = blocks.indexOf(anchor);
        bb.setParent(this);
        if (idx < 0) {
            blocks.add(bb);
        } else {
            blocks.add(idx, bb);
        }
    }

    public void removeBlock(BasicBlock bb) {
        for (BasicBlock succ : bb.getSuccessors()) {
            for (PhiInst phi : succ.getPhis()) {
                phi.removeIncoming(bb);
            }
        }
        blocks.remove(bb);
        bb.setParent(null);
    }

    /** 计算每个基本块在当前 CFG 中的直接前驱列表（按 blocks 顺序去重）。 */
    public Map<BasicBlock, List<BasicBlock>> computePredecessors() {
        Map<BasicBlock, List<BasicBlock>> preds = new LinkedHashMap<>();
        for (BasicBlock bb : blocks) {
            preds.put(bb, new ArrayList<>());
        }
        for (BasicBlock bb : blocks) {
            for (BasicBlock succ : bb.getSuccessors()) {
                List<BasicBlock> list = preds.get(succ);
                if (list != null && !list.contains(bb)) {
                    list.add(bb);
                }
            }
        }
        return preds;
    }

    /** 按需构建精确的 Value -> 使用者指令集合（避免在变形 Pass 中维护易腐败的双向缓存）。 */
    public Map<Value, Set<Instruction>> buildUseMap() {
        Map<Value, Set<Instruction>> useMap = new HashMap<>();
        for (BasicBlock bb : blocks) {
            for (Instruction inst : bb.getInstructions()) {
                for (Value op : inst.getOperands()) {
                    useMap.computeIfAbsent(op, k -> new LinkedHashSet<>()).add(inst);
                }
            }
        }
        return useMap;
    }

    /** 统计指令总数（用于内联与展开代价预算）。 */
    public int instructionCount() {
        int total = 0;
        for (BasicBlock bb : blocks) {
            total += bb.getInstructions().size();
        }
        return total;
    }

    /** 将函数内所有对 oldVal 的引用替换为 newVal。 */
    public void replaceAllUsesWith(Value oldVal, Value newVal) {
        if (oldVal.equals(newVal)) return;
        for (BasicBlock bb : blocks) {
            for (Instruction inst : bb.getInstructions()) {
                inst.replaceOperand(oldVal, newVal);
            }
        }
    }

    /** 使用预构建的 useMap 进行 O(uses) 替换并同步维护 useMap。 */
    public void replaceAllUsesWith(Value oldVal, Value newVal, Map<Value, Set<Instruction>> useMap) {
        if (oldVal.equals(newVal)) return;
        Set<Instruction> users = useMap.remove(oldVal);
        if (users == null || users.isEmpty()) return;
        Set<Instruction> newUsers = useMap.computeIfAbsent(newVal, k -> new LinkedHashSet<>());
        for (Instruction user : users) {
            user.replaceOperand(oldVal, newVal);
            newUsers.add(user);
        }
    }

    /** 为基本块与产生值的指令分配唯一合法的 LLVM 命名。 */
    public void assignUniqueNames() {
        if (isDeclaration) return;
        for (int i = 0; i < params.size(); i++) {
            params.get(i).setName("%arg" + i);
        }
        Set<String> usedLabels = new HashSet<>();
        int nextBlockId = 0;
        int nextValId = 0;
        for (int bIdx = 0; bIdx < blocks.size(); bIdx++) {
            BasicBlock bb = blocks.get(bIdx);
            if (bIdx == 0) {
                bb.setName("entry");
                usedLabels.add("entry");
            } else {
                String base = bb.getName();
                if (base == null || base.isEmpty() || base.equals("entry")) {
                    base = "bb";
                }
                base = sanitizeLabel(base);
                String candidate = base;
                while (usedLabels.contains(candidate)) {
                    candidate = base + "." + (nextBlockId++);
                }
                bb.setName(candidate);
                usedLabels.add(candidate);
            }
            for (Instruction inst : bb.getInstructions()) {
                if (inst.getType() != VoidType.VOID) {
                    inst.setName("%v" + (nextValId++));
                } else {
                    inst.setName("");
                }
            }
        }
    }

    private static String sanitizeLabel(String raw) {
        StringBuilder sb = new StringBuilder(raw.length());
        for (int i = 0; i < raw.length(); i++) {
            char c = raw.charAt(i);
            if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
                    || (c >= '0' && c <= '9') || c == '.' || c == '_' || c == '-') {
                sb.append(c);
            } else {
                sb.append('_');
            }
        }
        if (sb.length() == 0 || (sb.charAt(0) >= '0' && sb.charAt(0) <= '9')) {
            sb.insert(0, "b.");
        }
        return sb.toString();
    }
}
