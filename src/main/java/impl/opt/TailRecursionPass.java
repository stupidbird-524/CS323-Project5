package impl.opt;

import impl.analysis.AliasAnalysis;
import impl.ir.BasicBlock;
import impl.ir.Constant.ConstInt;
import impl.ir.Constant.Param;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.AllocaInst;
import impl.ir.Instruction.BinaryInst;
import impl.ir.Instruction.BinaryInst.Op;
import impl.ir.Instruction.BrInst;
import impl.ir.Instruction.CallInst;
import impl.ir.Instruction.PhiInst;
import impl.ir.Instruction.RetInst;
import impl.ir.Module;
import impl.ir.Type.IntType;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * 尾递归消除与累加器引入 Pass（Tail Recursion Elimination, TRE）。
 *
 * 1. 优化动机：将递归函数尾位置（含可结合的 + / * 累加尾递归）的自我调用转化为循环头 Phi + 分支回跳，
 *    消除函数调用栈帧创建、参数搬运及 clang -O0 下的寄存器保存开销。
 * 2. 核心算法：
 *    - 模式 A（直接尾递归）：识别 call @self(args) 紧邻 ret call 的模式；
 *    - 模式 B（累加器变换）：若所有自递归均为相同结合算符（ADD 或 MUL）的单用处 return call op k，
 *      引入循环头累加器 Phi（单位元 0 或 1），在其余返回路径补上 acc op val。
 *    拆分 entry 块的非 alloca 指令到 tre.header，为每个形参建立入口 Phi 并重写返回点为 br tre.header。
 * 3. 正确性边界：若函数内存在逃逸至任何 CallInst 的局部 AllocaInst（如局部数组传参给下层调用），
 *    则因无法直接复用单帧栈数组而保守放弃消除；32 位补码加法和乘法严格满足结合律与交换律。
 * 4. 示例：int gcd(int a, int b) { if (b==0) return a; return gcd(b, a%b); } -> 转为零调用循环。
 */
public final class TailRecursionPass implements IRPass {

    private record TailSite(BasicBlock block, CallInst call, BinaryInst accBin) {}

    @Override
    public String name() {
        return "TailRecursion";
    }

    @Override
    public boolean run(Module module) {
        boolean anyChanged = false;
        for (Function fn : module.getFunctions()) {
            if (!fn.isDeclaration() && !"main0".equals(fn.getName())) {
                anyChanged |= runOnFunction(fn);
            }
        }
        return anyChanged;
    }

    private boolean runOnFunction(Function fn) {
        BasicBlock entry = fn.entryBlock();
        if (entry == null) return false;

        // 若有局部 alloca 逃逸到任何 CallInst，禁止 TRE（避免递归各层共享同一栈帧）
        AliasAnalysis aa = new AliasAnalysis(fn);
        for (Instruction inst : entry.getInstructions()) {
            if (inst instanceof AllocaInst a && aa.isEscaped(a)) {
                return false;
            }
        }

        Map<Value, Set<Instruction>> useMap = fn.buildUseMap();
        List<TailSite> directSites = new ArrayList<>();
        List<TailSite> accumSites = new ArrayList<>();
        Op accumOp = null;
        int totalSelfCalls = 0;

        for (BasicBlock bb : fn.getBlocks()) {
            for (Instruction inst : bb.getInstructions()) {
                if (inst instanceof CallInst call && call.getCallee() == fn) {
                    totalSelfCalls++;
                }
            }
            if (!(bb.getTerminator() instanceof RetInst ret)) continue;
            Value rv = ret.getReturnValue();
            if (rv instanceof CallInst call && call.getCallee() == fn && call.getParent() == bb) {
                if (isLastBeforeRet(call, bb, ret) && useMap.getOrDefault(call, Set.of()).size() == 1) {
                    directSites.add(new TailSite(bb, call, null));
                }
            } else if (rv instanceof BinaryInst bin && bin.getParent() == bb
                    && (bin.getOp() == Op.ADD || bin.getOp() == Op.MUL)
                    && fn.getReturnType() == IntType.I32
                    && isLastBeforeRet(bin, bb, ret)
                    && useMap.getOrDefault(bin, Set.of()).size() == 1) {
                CallInst call = null;
                if (bin.getLhs() instanceof CallInst lc && lc.getCallee() == fn) {
                    call = lc;
                } else if (bin.getRhs() instanceof CallInst rc && rc.getCallee() == fn) {
                    call = rc;
                }
                if (call != null && call.getParent() == bb
                        && isLastBefore(call, bin, bb)
                        && useMap.getOrDefault(call, Set.of()).size() == 1) {
                    if (accumOp == null) accumOp = bin.getOp();
                    if (accumOp == bin.getOp()) {
                        accumSites.add(new TailSite(bb, call, bin));
                    }
                }
            }
        }

        boolean useAccum = false;
        List<TailSite> selected;
        if (!directSites.isEmpty() && accumSites.isEmpty()) {
            selected = directSites;
        } else if (!accumSites.isEmpty() && accumSites.size() == totalSelfCalls && directSites.isEmpty()) {
            // 仅当全部自调用都为同一种可结合累加模式时才修改内部累加器语义
            selected = accumSites;
            useAccum = true;
        } else if (!directSites.isEmpty()) {
            selected = directSites;
        } else {
            return false;
        }

        // 1. 拆分 entry：仅保留 alloca，将原有指令迁入 tre.header
        BasicBlock header = new BasicBlock("tre.header");
        fn.insertBlockAfter(entry, header);

        List<Instruction> entryInsts = new ArrayList<>(entry.getInstructions());
        for (Instruction inst : entryInsts) {
            if (!(inst instanceof AllocaInst)) {
                entry.removeInst(inst);
                header.addInst(inst);
            }
        }
        entry.addInst(new BrInst(header));

        // 把原函数中所有引用 entry 作为前驱的 Phi 更新为 tre.header
        for (BasicBlock bb : fn.getBlocks()) {
            if (bb == entry || bb == header) continue;
            for (PhiInst phi : bb.getPhis()) {
                phi.replaceIncomingBlock(entry, header);
            }
        }

        // 2. 在 tre.header 顶部插入形参 Phi
        List<Param> params = fn.getParams();
        List<PhiInst> paramPhis = new ArrayList<>(params.size());
        for (Param p : params) {
            PhiInst phi = new PhiInst(p.getType());
            fn.replaceAllUsesWith(p, phi);
            phi.addIncoming(entry, p);
            header.addFirst(phi);
            paramPhis.add(phi);
        }

        PhiInst accPhi = null;
        if (useAccum) {
            accPhi = new PhiInst(IntType.I32);
            accPhi.addIncoming(entry, ConstInt.i32(accumOp == Op.ADD ? 0 : 1));
            header.addFirst(accPhi);
        }

        // 3. 若为累加器模式，改写所有非尾递归的普通 return，补上 accPhi op retVal
        Set<BasicBlock> tailBlocks = new java.util.HashSet<>();
        for (TailSite site : selected) {
            tailBlocks.add(site.block());
        }
        if (useAccum) {
            for (BasicBlock bb : fn.getBlocks()) {
                if (tailBlocks.contains(bb)) continue;
                if (bb.getTerminator() instanceof RetInst ret && ret.getReturnValue() != null) {
                    Value baseVal = ret.getReturnValue();
                    BinaryInst combined = new BinaryInst(accumOp, IntType.I32, accPhi, baseVal);
                    bb.insertBefore(ret, combined);
                    ret.setOperand(0, combined);
                }
            }
        }

        // 4. 将选中尾递归点改写为跳转至 tre.header
        for (TailSite site : selected) {
            BasicBlock bb = site.block();
            RetInst ret = (RetInst) bb.getTerminator();
            List<Value> newArgs = new ArrayList<>(site.call().getOperands());

            for (int i = 0; i < params.size(); i++) {
                paramPhis.get(i).addIncoming(bb, newArgs.get(i));
            }
            if (useAccum) {
                BinaryInst ab = site.accBin();
                Value accOperand = (ab.getLhs() == site.call()) ? ab.getRhs() : ab.getLhs();
                BinaryInst nextAcc = new BinaryInst(accumOp, IntType.I32, accPhi, accOperand);
                bb.insertBefore(ab, nextAcc);
                accPhi.addIncoming(bb, nextAcc);
                ab.removeFromParent();
            }

            site.call().removeFromParent();
            bb.removeInst(ret);
            bb.addInst(new BrInst(header));
        }

        return true;
    }

    private static boolean isLastBeforeRet(Instruction inst, BasicBlock bb, RetInst ret) {
        List<Instruction> list = bb.getInstructions();
        int idx = list.indexOf(inst);
        return idx >= 0 && idx == list.size() - 2 && list.get(idx + 1) == ret;
    }

    private static boolean isLastBefore(Instruction first, Instruction second, BasicBlock bb) {
        List<Instruction> list = bb.getInstructions();
        int idx = list.indexOf(first);
        return idx >= 0 && idx + 1 < list.size() && list.get(idx + 1) == second;
    }
}
