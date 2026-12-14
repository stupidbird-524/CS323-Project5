package impl.ir;

import generated.Splc;
import generated.SplcBaseVisitor;
import impl.ir.Constant.ConstInt;
import impl.ir.Constant.GlobalVar;
import impl.ir.Constant.Param;
import impl.ir.Constant.ZeroInit;
import impl.ir.Instruction.AllocaInst;
import impl.ir.Instruction.BinaryInst;
import impl.ir.Instruction.BrInst;
import impl.ir.Instruction.CallInst;
import impl.ir.Instruction.CastInst;
import impl.ir.Instruction.CondBrInst;
import impl.ir.Instruction.GetElementPtrInst;
import impl.ir.Instruction.ICmpInst;
import impl.ir.Instruction.LoadInst;
import impl.ir.Instruction.MemSetInst;
import impl.ir.Instruction.PhiInst;
import impl.ir.Instruction.RetInst;
import impl.ir.Instruction.StoreInst;
import impl.ir.Type.ArrayType;
import impl.ir.Type.IntType;
import impl.ir.Type.PtrType;
import impl.ir.Type.StructType;
import impl.ir.Type.StructType.Field;
import java.math.BigInteger;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/**
 * 将 ANTLR ParseTree (Splc.ProgramContext) 翻译为规范、无优化的结构化内存 SSA IR (Module)。
 * 局部整数、结构体及数组均通过 entry 中的 alloca 表示，由后续 Mem2Reg / SROA Pass 提升至纯 SSA 寄存器。
 */
public final class IRBuilder extends SplcBaseVisitor<IRBuilder.Operand> {

    public sealed interface Operand permits ValueOp, AddrOp {
        Type type();
    }

    public record ValueOp(Value value) implements Operand {
        @Override
        public Type type() {
            return value.getType();
        }
    }

    public record AddrOp(Value ptr, Type pointeeType) implements Operand {
        @Override
        public Type type() {
            return pointeeType;
        }
    }

    private final Module module = new Module();
    private final Deque<Map<String, AddrOp>> scopes = new ArrayDeque<>();

    private Function currentFunction;
    private BasicBlock entryBlock;
    private int entryAllocaInsertIndex;
    private BasicBlock currentBlock;
    private Function splPowFn;

    public Module build(Splc.ProgramContext tree) {
        visit(tree);
        return module;
    }

    private void emit(Instruction inst) {
        currentBlock.addInst(inst);
    }

    private AllocaInst allocateInEntry(Type type) {
        AllocaInst alloca = new AllocaInst(type);
        alloca.setParent(entryBlock);
        entryBlock.mutableInstructions().add(entryAllocaInsertIndex++, alloca);
        return alloca;
    }

    private Value value(Splc.ExpressionContext expr) {
        Operand op = visit(expr);
        if (op instanceof ValueOp v) {
            return v.value();
        }
        AddrOp addr = (AddrOp) op;
        LoadInst load = new LoadInst(addr.pointeeType(), addr.ptr());
        emit(load);
        return load;
    }

    private AddrOp addressForAccess(Operand op) {
        if (op instanceof AddrOp addr) {
            return addr;
        }
        Value val = ((ValueOp) op).value();
        AllocaInst tmp = allocateInEntry(val.getType());
        emit(new StoreInst(val, tmp));
        return new AddrOp(tmp, val.getType());
    }

    private AddrOp lookup(String name) {
        for (Map<String, AddrOp> scope : scopes) {
            AddrOp found = scope.get(name);
            if (found != null) return found;
        }
        GlobalVar g = module.getGlobal(name);
        if (g != null) {
            return new AddrOp(g, g.getValueType());
        }
        throw new IllegalArgumentException("Unknown variable: " + name);
    }

    private Type baseType(Splc.TypeContext ctx) {
        if (ctx.INT() != null) {
            return IntType.I32;
        }
        String name = ctx.Identifier().getText();
        StructType st = module.getStruct(name);
        if (st == null) {
            throw new IllegalArgumentException("Unknown struct: " + name);
        }
        return st;
    }

    private Type declaredType(Splc.VariableDeclContext ctx) {
        Type t = baseType(ctx.type());
        List<Splc.ArrayDimensionContext> dims = ctx.arrayDimension();
        for (int i = dims.size() - 1; i >= 0; i--) {
            long len = Long.parseLong(dims.get(i).Number().getText());
            t = new ArrayType(len, t);
        }
        return t;
    }

    @Override
    public Operand visitProgram(Splc.ProgramContext ctx) {
        module.addFunction(new Function("read", "@read", true, true, IntType.I32, List.of()));
        module.addFunction(new Function("write", "@write", true, true, IntType.I32,
                List.of(new Param("n", IntType.I32, null, 0))));
        splPowFn = new Function("__spl_pow", "@__spl_pow", true, true, IntType.I32,
                List.of(new Param("a", IntType.I32, null, 0), new Param("b", IntType.I32, null, 1)));
        module.addFunction(splPowFn);

        for (Splc.GlobalDefContext def : ctx.globalDef()) {
            if (def.functionDef() == null) {
                visit(def);
            }
        }
        for (Splc.GlobalDefContext def : ctx.globalDef()) {
            if (def.functionDef() != null) {
                visit(def.functionDef());
            }
        }
        return null;
    }

    @Override
    public Operand visitStructDef(Splc.StructDefContext ctx) {
        String name = ctx.Identifier().getText();
        List<Field> fields = new ArrayList<>();
        for (Splc.FieldDefContext def : ctx.fieldDef()) {
            Splc.VariableDeclContext decl = def.variableDecl();
            Type fType = declaredType(decl);
            fields.add(new Field(fields.size(), decl.Identifier().getText(), fType));
        }
        module.addStruct(new StructType(name, fields));
        return null;
    }

    @Override
    public Operand visitGlobalVarDef(Splc.GlobalVarDefContext ctx) {
        String name = ctx.variableDecl().Identifier().getText();
        Type type = declaredType(ctx.variableDecl());
        module.addGlobal(new GlobalVar(name, type));
        return null;
    }

    @Override
    public Operand visitFunctionDef(Splc.FunctionDefContext ctx) {
        String name = ctx.Identifier().getText();
        boolean isEntry = name.equals("main0");
        String symbol = isEntry ? "@main0" : "@fn." + name;
        Type returnType = baseType(ctx.type());

        List<Splc.ParameterContext> paramCtxs = ctx.parameterList() == null
                ? List.of() : ctx.parameterList().parameter();
        List<Param> params = new ArrayList<>(paramCtxs.size());
        List<Type> splParamTypes = new ArrayList<>(paramCtxs.size());
        for (int i = 0; i < paramCtxs.size(); i++) {
            Splc.VariableDeclContext decl = paramCtxs.get(i).variableDecl();
            Type t = declaredType(decl);
            splParamTypes.add(t);
            String pName = decl.Identifier().getText();
            if (t instanceof ArrayType) {
                params.add(new Param(pName, PtrType.PTR, t, i));
            } else {
                params.add(new Param(pName, t, null, i));
            }
        }

        Function fn = new Function(name, symbol, false, isEntry, returnType, params);
        module.addFunction(fn);

        currentFunction = fn;
        entryBlock = new BasicBlock("entry");
        entryAllocaInsertIndex = 0;
        fn.addBlock(entryBlock);
        currentBlock = entryBlock;

        scopes.push(new HashMap<>());
        for (int i = 0; i < params.size(); i++) {
            Param param = params.get(i);
            Type splType = splParamTypes.get(i);
            if (splType instanceof ArrayType) {
                scopes.peek().put(param.getSplName(), new AddrOp(param, splType));
            } else {
                AllocaInst slot = allocateInEntry(splType);
                emit(new StoreInst(param, slot));
                scopes.peek().put(param.getSplName(), new AddrOp(slot, splType));
            }
        }

        emitStatements(ctx.block());
        scopes.pop();

        if (currentBlock != null) {
            emit(new RetInst(ZeroInit.of(returnType)));
        }

        currentFunction = null;
        entryBlock = null;
        currentBlock = null;
        return null;
    }

    @Override
    public Operand visitBlock(Splc.BlockContext ctx) {
        scopes.push(new HashMap<>());
        emitStatements(ctx);
        scopes.pop();
        return null;
    }

    private void emitStatements(Splc.BlockContext ctx) {
        for (Splc.StatementContext stmt : ctx.statement()) {
            if (currentBlock == null) {
                break;
            }
            visit(stmt);
        }
    }

    @Override
    public Operand visitLocalVarDef(Splc.LocalVarDefContext ctx) {
        Type type = declaredType(ctx.variableDecl());
        String name = ctx.variableDecl().Identifier().getText();
        AllocaInst slot = allocateInEntry(type);
        scopes.peek().put(name, new AddrOp(slot, type));

        if (ctx.expression() != null) {
            Value init = value(ctx.expression());
            emit(new StoreInst(init, slot));
        } else if (type == IntType.I32) {
            emit(new StoreInst(ConstInt.i32(0), slot));
        } else {
            long bytes = type.byteSize();
            if (bytes > 0 && bytes <= 16) {
                emit(new StoreInst(ZeroInit.of(type), slot));
            } else if (bytes > 16) {
                emit(new MemSetInst(slot, ConstInt.i8(0), ConstInt.i64(bytes)));
            }
        }
        return null;
    }

    @Override
    public Operand visitExpressionStatement(Splc.ExpressionStatementContext ctx) {
        visit(ctx.expression());
        return null;
    }

    @Override
    public Operand visitReturnStatement(Splc.ReturnStatementContext ctx) {
        Value retVal = value(ctx.expression());
        emit(new RetInst(retVal));
        currentBlock = null;
        return null;
    }

    @Override
    public Operand visitIfStatement(Splc.IfStatementContext ctx) {
        Value cond = truthValue(ctx.expression());
        BasicBlock thenBlock = new BasicBlock("if.then");
        boolean hasElse = ctx.block().size() == 2;
        BasicBlock elseBlock = hasElse ? new BasicBlock("if.else") : null;
        BasicBlock mergeBlock = new BasicBlock("if.end");

        emit(new CondBrInst(cond, thenBlock, hasElse ? elseBlock : mergeBlock));

        currentFunction.addBlock(thenBlock);
        currentBlock = thenBlock;
        visit(ctx.block(0));
        boolean thenOpen = currentBlock != null;
        if (thenOpen) {
            emit(new BrInst(mergeBlock));
        }

        boolean elseOpen = !hasElse;
        if (hasElse) {
            currentFunction.addBlock(elseBlock);
            currentBlock = elseBlock;
            visit(ctx.block(1));
            elseOpen = currentBlock != null;
            if (elseOpen) {
                emit(new BrInst(mergeBlock));
            }
        }

        if (!thenOpen && !elseOpen) {
            currentBlock = null;
            return null;
        }

        currentFunction.addBlock(mergeBlock);
        currentBlock = mergeBlock;
        return null;
    }

    @Override
    public Operand visitWhileStatement(Splc.WhileStatementContext ctx) {
        BasicBlock condBlock = new BasicBlock("while.cond");
        BasicBlock bodyBlock = new BasicBlock("while.body");
        BasicBlock endBlock = new BasicBlock("while.end");

        emit(new BrInst(condBlock));

        currentFunction.addBlock(condBlock);
        currentBlock = condBlock;
        Value cond = truthValue(ctx.expression());
        emit(new CondBrInst(cond, bodyBlock, endBlock));

        currentFunction.addBlock(bodyBlock);
        currentBlock = bodyBlock;
        visit(ctx.block());
        if (currentBlock != null) {
            emit(new BrInst(condBlock));
        }

        currentFunction.addBlock(endBlock);
        currentBlock = endBlock;
        return null;
    }

    @Override
    public Operand visitIntegerLiteral(Splc.IntegerLiteralContext ctx) {
        int val = new BigInteger(ctx.Number().getText()).intValue();
        return new ValueOp(ConstInt.i32(val));
    }

    @Override
    public Operand visitParenthesized(Splc.ParenthesizedContext ctx) {
        return visit(ctx.expression());
    }

    @Override
    public Operand visitVariable(Splc.VariableContext ctx) {
        return lookup(ctx.Identifier().getText());
    }

    @Override
    public Operand visitAssignment(Splc.AssignmentContext ctx) {
        AddrOp lhs = (AddrOp) visit(ctx.expression(0));
        Value rhs = value(ctx.expression(1));
        emit(new StoreInst(rhs, lhs.ptr()));
        return new ValueOp(rhs);
    }

    @Override
    public Operand visitIndex(Splc.IndexContext ctx) {
        AddrOp base = addressForAccess(visit(ctx.expression(0)));
        ArrayType arr = (ArrayType) base.pointeeType();
        Value index = value(ctx.expression(1));
        GetElementPtrInst gep = new GetElementPtrInst(
                arr, arr.element(), base.ptr(), List.of(ConstInt.i32(0), index));
        emit(gep);
        return new AddrOp(gep, arr.element());
    }

    @Override
    public Operand visitMember(Splc.MemberContext ctx) {
        AddrOp base = addressForAccess(visit(ctx.expression()));
        StructType st = (StructType) base.pointeeType();
        Field field = st.fieldByName(ctx.Identifier().getText());
        GetElementPtrInst gep = new GetElementPtrInst(
                st, field.type(), base.ptr(), List.of(ConstInt.i32(0), ConstInt.i32(field.index())));
        emit(gep);
        return new AddrOp(gep, field.type());
    }

    @Override
    public Operand visitCall(Splc.CallContext ctx) {
        String name = ctx.Identifier().getText();
        Function callee = module.getFunction(name);
        if (callee == null) {
            throw new IllegalArgumentException("Unknown function: " + name);
        }
        List<Value> args = new ArrayList<>();
        if (ctx.argumentList() != null) {
            List<Splc.ExpressionContext> exprs = ctx.argumentList().expression();
            List<Param> formals = callee.getParams();
            for (int i = 0; i < exprs.size(); i++) {
                Splc.ExpressionContext expr = exprs.get(i);
                if (formals.get(i).getPointeeType() instanceof ArrayType) {
                    args.add(addressForAccess(visit(expr)).ptr());
                } else {
                    args.add(value(expr));
                }
            }
        }
        CallInst call = new CallInst(callee, args);
        emit(call);
        return new ValueOp(call);
    }

    @Override
    public Operand visitUnary(Splc.UnaryContext ctx) {
        Value operand = value(ctx.expression());
        return switch (ctx.op.getType()) {
            case Splc.PLUS -> new ValueOp(operand);
            case Splc.MINUS -> {
                BinaryInst neg = new BinaryInst(BinaryInst.Op.SUB, IntType.I32, ConstInt.i32(0), operand);
                emit(neg);
                yield new ValueOp(neg);
            }
            case Splc.NOT -> {
                ICmpInst cmp = new ICmpInst(ICmpInst.Pred.EQ, operand, ConstInt.i32(0));
                emit(cmp);
                CastInst zext = new CastInst(CastInst.Op.ZEXT, IntType.I32, cmp);
                emit(zext);
                yield new ValueOp(zext);
            }
            default -> throw new IllegalArgumentException("Unknown unary op: " + ctx.op.getText());
        };
    }

    @Override
    public Operand visitBinary(Splc.BinaryContext ctx) {
        Value left = value(ctx.expression(0));
        Value right = value(ctx.expression(1));
        int op = ctx.op.getType();
        if (op == Splc.POW) {
            CallInst powCall = new CallInst(splPowFn, List.of(left, right));
            emit(powCall);
            return new ValueOp(powCall);
        }
        ICmpInst.Pred pred = comparisonPred(op);
        if (pred != null) {
            ICmpInst cmp = new ICmpInst(pred, left, right);
            emit(cmp);
            CastInst zext = new CastInst(CastInst.Op.ZEXT, IntType.I32, cmp);
            emit(zext);
            return new ValueOp(zext);
        }
        BinaryInst.Op binOp = switch (op) {
            case Splc.PLUS -> BinaryInst.Op.ADD;
            case Splc.MINUS -> BinaryInst.Op.SUB;
            case Splc.MUL -> BinaryInst.Op.MUL;
            case Splc.DIV -> BinaryInst.Op.SDIV;
            case Splc.MOD -> BinaryInst.Op.SREM;
            default -> throw new IllegalArgumentException("Unknown binary op: " + ctx.op.getText());
        };
        BinaryInst inst = new BinaryInst(binOp, IntType.I32, left, right);
        emit(inst);
        return new ValueOp(inst);
    }

    @Override
    public Operand visitLogical(Splc.LogicalContext ctx) {
        Value left = truthValue(ctx.expression(0));
        BasicBlock leftEnd = currentBlock;
        BasicBlock rhsBlock = new BasicBlock("logic.rhs");
        BasicBlock endBlock = new BasicBlock("logic.end");
        boolean isAnd = ctx.op.getType() == Splc.AND;
        emit(isAnd ? new CondBrInst(left, rhsBlock, endBlock) : new CondBrInst(left, endBlock, rhsBlock));

        currentFunction.addBlock(rhsBlock);
        currentBlock = rhsBlock;
        Value right = truthValue(ctx.expression(1));
        BasicBlock rightEnd = currentBlock;
        emit(new BrInst(endBlock));

        currentFunction.addBlock(endBlock);
        currentBlock = endBlock;
        PhiInst phi = new PhiInst(IntType.I1);
        phi.addIncoming(leftEnd, ConstInt.i1(!isAnd));
        phi.addIncoming(rightEnd, right);
        emit(phi);
        CastInst zext = new CastInst(CastInst.Op.ZEXT, IntType.I32, phi);
        emit(zext);
        return new ValueOp(zext);
    }

    private Value truthValue(Splc.ExpressionContext expr) {
        while (expr instanceof Splc.ParenthesizedContext p) {
            expr = p.expression();
        }
        if (expr instanceof Splc.BinaryContext bin) {
            ICmpInst.Pred pred = comparisonPred(bin.op.getType());
            if (pred != null) {
                Value l = value(bin.expression(0));
                Value r = value(bin.expression(1));
                ICmpInst cmp = new ICmpInst(pred, l, r);
                emit(cmp);
                return cmp;
            }
        }
        Value v = value(expr);
        ICmpInst neZero = new ICmpInst(ICmpInst.Pred.NE, v, ConstInt.i32(0));
        emit(neZero);
        return neZero;
    }

    private static ICmpInst.Pred comparisonPred(int op) {
        return switch (op) {
            case Splc.LT -> ICmpInst.Pred.SLT;
            case Splc.LE -> ICmpInst.Pred.SLE;
            case Splc.GT -> ICmpInst.Pred.SGT;
            case Splc.GE -> ICmpInst.Pred.SGE;
            case Splc.EQ -> ICmpInst.Pred.EQ;
            case Splc.NEQ -> ICmpInst.Pred.NE;
            default -> null;
        };
    }
}
