package impl.ir;

import impl.ir.Instruction.PhiInst;
import impl.ir.Instruction.TerminatorInst;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;

/**
 * SSA IR 基本块，维护有序指令列表及其与所属函数的关系。
 */
public final class BasicBlock {
    private String name;
    private Function parent;
    private final List<Instruction> instructions = new ArrayList<>();

    public BasicBlock(String name) {
        this.name = name;
    }

    public String getName() {
        return name;
    }

    public void setName(String name) {
        this.name = name;
    }

    public Function getParent() {
        return parent;
    }

    public void setParent(Function parent) {
        this.parent = parent;
    }

    public List<Instruction> getInstructions() {
        return Collections.unmodifiableList(instructions);
    }

    public List<Instruction> mutableInstructions() {
        return instructions;
    }

    public boolean isEmpty() {
        return instructions.isEmpty();
    }

    public void addInst(Instruction inst) {
        inst.setParent(this);
        instructions.add(inst);
    }

    public void addFirst(Instruction inst) {
        inst.setParent(this);
        instructions.add(0, inst);
    }

    public void addBeforeNonPhis(Instruction inst) {
        int idx = 0;
        while (idx < instructions.size() && instructions.get(idx) instanceof PhiInst) {
            idx++;
        }
        inst.setParent(this);
        instructions.add(idx, inst);
    }

    public void addAfterAllocas(Instruction inst) {
        int idx = 0;
        while (idx < instructions.size()
                && (instructions.get(idx) instanceof PhiInst || instructions.get(idx) instanceof Instruction.AllocaInst)) {
            idx++;
        }
        inst.setParent(this);
        instructions.add(idx, inst);
    }

    public void addBeforeTerminator(Instruction inst) {
        int idx = instructions.size();
        if (idx > 0 && instructions.get(idx - 1) instanceof TerminatorInst) {
            idx--;
        }
        inst.setParent(this);
        instructions.add(idx, inst);
    }

    public void insertBefore(Instruction anchor, Instruction inst) {
        int idx = instructions.indexOf(anchor);
        if (idx < 0) {
            throw new IllegalArgumentException("Anchor instruction not in block " + name);
        }
        inst.setParent(this);
        instructions.add(idx, inst);
    }

    public void insertAfter(Instruction anchor, Instruction inst) {
        int idx = instructions.indexOf(anchor);
        if (idx < 0) {
            throw new IllegalArgumentException("Anchor instruction not in block " + name);
        }
        inst.setParent(this);
        instructions.add(idx + 1, inst);
    }

    public boolean removeInst(Instruction inst) {
        if (instructions.remove(inst)) {
            if (inst.getParent() == this) {
                inst.setParent(null);
            }
            return true;
        }
        return false;
    }

    public TerminatorInst getTerminator() {
        if (instructions.isEmpty()) return null;
        Instruction last = instructions.get(instructions.size() - 1);
        return last instanceof TerminatorInst term ? term : null;
    }

    public boolean isTerminated() {
        return getTerminator() != null;
    }

    public List<BasicBlock> getSuccessors() {
        TerminatorInst term = getTerminator();
        return term == null ? List.of() : term.getSuccessors();
    }

    public List<PhiInst> getPhis() {
        List<PhiInst> phis = new ArrayList<>();
        for (Instruction inst : instructions) {
            if (inst instanceof PhiInst phi) {
                phis.add(phi);
            } else {
                break;
            }
        }
        return phis;
    }

    public void replaceSuccessor(BasicBlock oldTarget, BasicBlock newTarget) {
        TerminatorInst term = getTerminator();
        if (term != null) {
            term.replaceSuccessor(oldTarget, newTarget);
        }
    }

    @Override
    public String toString() {
        return name;
    }
}
