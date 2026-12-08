package impl;

import generated.Splc;
import generated.SplcBaseVisitor;

import java.util.ArrayDeque;
import java.util.Deque;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.StringJoiner;

/** 将合法的 SPL 语法树翻译为 LLVM IR。 */
public class IRGenerator extends SplcBaseVisitor<IRGenerator.Operand> {
    // 类型表示。数组逐维记录长度和元素类型，结构体通过名称查找字段布局。
    private sealed interface Type permits IntegerType, ArrayType, StructType {
        String llvm();

        default String llvmParameter() {
            return llvm();
        }
    }

    private enum IntegerType implements Type {
        INT;

        @Override
        public String llvm() {
            return "i32";
        }
    }

    private static final Type INT = IntegerType.INT;

    private record ArrayType(long length, Type element) implements Type {
        @Override
        public String llvm() {
            return "[" + length + " x " + element.llvm() + "]";
        }

        @Override
        public String llvmParameter() {
            return "ptr";
        }
    }

    private record StructType(String name) implements Type {
        @Override
        public String llvm() {
            return "%struct." + name;
        }
    }

    private record Field(int index, Type type) {}

    // 表达式结果。Value 表示可直接用于计算的值，Address 保留存储地址及其中对象的类型。
    sealed interface Operand permits Value, Address {
        Type type();
    }

    private record Value(Type type, String ir) implements Operand {
        String typed() {
            return type.llvm() + " " + ir;
        }
    }

    private record Address(Type type, String ir) implements Operand {
        String typed() {
            return "ptr " + ir;
        }
    }

    private record Function(String symbol, Type returnType, List<Type> parameterTypes) {}

    // 模块与函数的输出缓冲区。局部对象的 alloca 集中放在函数入口块。
    private final StringBuilder ir = new StringBuilder();
    private final StringBuilder entryAllocations = new StringBuilder();
    private final StringBuilder body = new StringBuilder();

    // 符号表。局部作用域按栈维护，栈顶对应当前块。
    private final Map<StructType, Map<String, Field>> structFields = new HashMap<>();
    private final Map<String, Address> globals = new HashMap<>();
    private final Deque<Map<String, Address>> scopes = new ArrayDeque<>();
    private final Map<String, Function> functions = new HashMap<>();
    private int nextTemporary;
    private int nextLabel;
    // 当前路径发出终结指令后置空，后续指令须从新的基本块开始。
    private String currentBlock;

    /** 课程框架调用的入口，返回整个模块的 IR 文本。 */
    public String generate(Splc.ProgramContext tree) {
        ir.setLength(0);
        structFields.clear();
        globals.clear();
        scopes.clear();
        functions.clear();
        visit(tree);
        return ir.toString();
    }

    private void emit(String line) {
        ir.append(line).append('\n');
    }

    private void instruction(String text) {
        body.append("  ").append(text).append('\n');
    }

    private String temporary() {
        return "%v" + nextTemporary++;
    }

    private String result(String text) {
        String name = temporary();
        instruction(name + " = " + text);
        return name;
    }

    // 基本块与终结指令。分支和 return 都会结束当前块。
    private String label(String prefix) {
        return prefix + "." + nextLabel++;
    }

    private void startBlock(String label) {
        body.append(label).append(":\n");
        currentBlock = label;
    }

    private void terminate(String text) {
        instruction(text);
        currentBlock = null;
    }

    private boolean branchIfOpen(String target) {
        if (currentBlock == null) {
            return false;
        }
        terminate("br label %" + target);
        return true;
    }

    private void conditionalBranch(String flag, String whenTrue, String whenFalse) {
        terminate("br i1 " + flag + ", label %" + whenTrue + ", label %" + whenFalse);
    }

    // 内存读写。需要表达式的值时，才把地址通过 load 转换成值。
    private Value value(Splc.ExpressionContext expression) {
        Operand operand = visit(expression);
        if (operand instanceof Address address) {
            return new Value(address.type(), result("load " + address.type().llvm() + ", " + address.typed()));
        }
        return (Value) operand;
    }

    private Address allocate(Type type) {
        String name = temporary();
        entryAllocations.append("  ").append(name).append(" = alloca ").append(type.llvm()).append('\n');
        return new Address(type, name);
    }

    private void store(Value value, Address address) {
        instruction("store " + value.typed() + ", " + address.typed());
    }

    private Address addressForAccess(Operand operand) {
        if (operand instanceof Address address) {
            return address;
        }
        // 按值产生的复合对象先存入临时空间，再用 GEP 定位子对象。
        Value value = (Value) operand;
        Address address = allocate(value.type());
        store(value, address);
        return address;
    }

    private Address elementAddress(Address base, Type element, String index) {
        String pointer = result("getelementptr " + base.type().llvm() + ", " + base.typed() + ", i32 0, " + index);
        return new Address(element, pointer);
    }

    private Type baseType(Splc.TypeContext ctx) {
        return ctx.INT() != null ? INT : new StructType(ctx.Identifier().getText());
    }

    private Type declaredType(Splc.VariableDeclContext ctx) {
        Type type = baseType(ctx.type());
        List<Splc.ArrayDimensionContext> dimensions = ctx.arrayDimension();
        // 从内到外构造数组类型，例如 int a[2][3] 对应 [2 x [3 x i32]]。
        for (int index = dimensions.size() - 1; index >= 0; index--) {
            long length = Long.parseLong(dimensions.get(index).Number().getText());
            type = new ArrayType(length, type);
        }
        return type;
    }

    // 模块生成。先声明运行时函数并登记结构体和全局变量，再按源码顺序翻译函数。
    @Override
    public Operand visitProgram(Splc.ProgramContext ctx) {
        declareBuiltin("read", List.of());
        declareBuiltin("write", List.of(INT));
        emit("declare i32 @__spl_pow(i32, i32)");
        emit("");
        for (Splc.GlobalDefContext definition : ctx.globalDef()) {
            if (definition.functionDef() == null) {
                visit(definition);
            }
        }
        for (Splc.GlobalDefContext definition : ctx.globalDef()) {
            if (definition.functionDef() != null) {
                visit(definition.functionDef());
            }
        }
        return null;
    }

    private void declareBuiltin(String name, List<Type> parameterTypes) {
        Function function = new Function("@" + name, INT, parameterTypes);
        functions.put(name, function);
        String types = String.join(", ", parameterTypes.stream().map(Type::llvmParameter).toList());
        emit("declare " + function.returnType().llvm() + " " + function.symbol() + "(" + types + ")");
    }

    // 函数定义。main0 使用运行时约定的入口名称。
    @Override
    public Operand visitFunctionDef(Splc.FunctionDefContext ctx) {
        List<Splc.ParameterContext> parameters = ctx.parameterList() == null
            ? List.of()
            : ctx.parameterList().parameter();
        String name = ctx.Identifier().getText();
        boolean isEntry = name.equals("main0");
        String symbol = isEntry ? "@main0" : "@fn." + name;
        List<Type> parameterTypes = parameters.stream()
            .map(parameter -> declaredType(parameter.variableDecl()))
            .toList();
        Function function = new Function(symbol, baseType(ctx.type()), parameterTypes);
        // 进入函数体前登记签名，使函数可以调用自身及此前定义的函数。
        functions.put(name, function);

        nextTemporary = 0;
        nextLabel = 0;
        entryAllocations.setLength(0);
        body.setLength(0);
        currentBlock = "entry";
        scopes.push(new HashMap<>());

        // 数组参数直接绑定调用方地址，整数和结构体参数存入函数自己的局部空间。
        StringJoiner formals = new StringJoiner(", ");
        for (int index = 0; index < parameters.size(); index++) {
            Type type = parameterTypes.get(index);
            String incoming = "%arg" + index;
            String parameterName = parameters.get(index).variableDecl().Identifier().getText();
            formals.add(type.llvmParameter() + " " + incoming);
            Address address;
            if (type instanceof ArrayType) {
                address = new Address(type, incoming);
            } else {
                address = allocate(type);
                store(new Value(type, incoming), address);
            }
            scopes.peek().put(parameterName, address);
        }
        emitStatements(ctx.block());
        scopes.pop();
        if (currentBlock != null) {
            terminate("ret " + function.returnType().llvm() + " zeroinitializer");
        }

        String linkage = isEntry ? "" : "internal ";
        emit("define " + linkage + function.returnType().llvm() + " " + symbol + "(" + formals + ") {");
        emit("entry:");
        ir.append(entryAllocations).append(body);
        emit("}");
        emit("");
        return null;
    }

    // 结构体布局。字段按声明顺序编号，成员访问用这个编号生成 GEP。
    @Override
    public Operand visitStructDef(Splc.StructDefContext ctx) {
        StructType type = new StructType(ctx.Identifier().getText());
        Map<String, Field> fields = new HashMap<>();
        StringJoiner members = new StringJoiner(", ");
        for (Splc.FieldDefContext definition : ctx.fieldDef()) {
            Splc.VariableDeclContext declaration = definition.variableDecl();
            Type fieldType = declaredType(declaration);
            fields.put(declaration.Identifier().getText(), new Field(fields.size(), fieldType));
            members.add(fieldType.llvm());
        }
        structFields.put(type, fields);
        emit(type.llvm() + " = type { " + members + " }");
        return null;
    }

    @Override
    public Operand visitGlobalVarDef(Splc.GlobalVarDefContext ctx) {
        String name = ctx.variableDecl().Identifier().getText();
        Address address = new Address(declaredType(ctx.variableDecl()), "@global." + name);
        globals.put(name, address);
        emit(address.ir() + " = internal global " + address.type().llvm() + " zeroinitializer");
        return null;
    }

    // 块作用域。离开块时弹出这一层绑定，让外层同名变量恢复可见。
    @Override
    public Operand visitBlock(Splc.BlockContext ctx) {
        scopes.push(new HashMap<>());
        emitStatements(ctx);
        scopes.pop();
        return null;
    }

    private void emitStatements(Splc.BlockContext ctx) {
        for (Splc.StatementContext statement : ctx.statement()) {
            if (currentBlock == null) {
                break;
            }
            visit(statement);
        }
    }

    @Override
    public Operand visitLocalVarDef(Splc.LocalVarDefContext ctx) {
        Type type = declaredType(ctx.variableDecl());
        Address address = allocate(type);
        scopes.peek().put(ctx.variableDecl().Identifier().getText(), address);
        // alloca 在入口块，初始化在声明处执行，因此循环中的声明每轮都会重新初始化。
        Value initial = ctx.expression() == null
            ? new Value(type, "zeroinitializer")
            : value(ctx.expression());
        store(initial, address);
        return null;
    }

    @Override
    public Operand visitExpressionStatement(Splc.ExpressionStatementContext ctx) {
        visit(ctx.expression());
        return null;
    }

    // 控制流语句。只在仍可继续执行的路径上添加通往后续块的跳转。
    @Override
    public Operand visitReturnStatement(Splc.ReturnStatementContext ctx) {
        terminate("ret " + value(ctx.expression()).typed());
        return null;
    }

    @Override
    public Operand visitIfStatement(Splc.IfStatementContext ctx) {
        String condition = truthValue(ctx.expression());
        String thenBlock = label("if.then");
        String merge = label("if.end");
        boolean hasElse = ctx.block().size() == 2;
        String elseBlock = hasElse ? label("if.else") : merge;
        conditionalBranch(condition, thenBlock, elseBlock);

        startBlock(thenBlock);
        visit(ctx.block(0));
        boolean thenFallsThrough = branchIfOpen(merge);

        if (hasElse) {
            startBlock(elseBlock);
            visit(ctx.block(1));
            boolean elseFallsThrough = branchIfOpen(merge);
            // 两个分支都已终结时，汇合块没有前驱。
            if (!thenFallsThrough && !elseFallsThrough) {
                return null;
            }
        }
        startBlock(merge);
        return null;
    }

    @Override
    public Operand visitWhileStatement(Splc.WhileStatementContext ctx) {
        String check = label("while.check");
        String loop = label("while.body");
        String exit = label("while.end");
        terminate("br label %" + check);

        // 循环回边跳回条件块，每次迭代前都会重新求值。
        startBlock(check);
        conditionalBranch(truthValue(ctx.expression()), loop, exit);

        startBlock(loop);
        visit(ctx.block());
        branchIfOpen(check);
        startBlock(exit);
        return null;
    }

    @Override
    public Operand visitIntegerLiteral(Splc.IntegerLiteralContext ctx) {
        return new Value(INT, ctx.Number().getText());
    }

    @Override
    public Operand visitParenthesized(Splc.ParenthesizedContext ctx) {
        return visit(ctx.expression());
    }

    @Override
    public Operand visitVariable(Splc.VariableContext ctx) {
        String name = ctx.Identifier().getText();
        for (Map<String, Address> scope : scopes) {
            Address address = scope.get(name);
            if (address != null) {
                return address;
            }
        }
        Address address = globals.get(name);
        if (address == null) {
            throw new IllegalArgumentException("Unknown variable " + name);
        }
        return address;
    }

    @Override
    public Operand visitAssignment(Splc.AssignmentContext ctx) {
        // 先求左侧地址，再求右侧的值。写入后返回该值，支持链式赋值。
        Address destination = (Address) visit(ctx.expression(0));
        Value assigned = value(ctx.expression(1));
        store(assigned, destination);
        return assigned;
    }

    // 复合对象访问。每次下标或成员访问推进一层，并保留子对象的类型。
    @Override
    public Operand visitIndex(Splc.IndexContext ctx) {
        Address base = addressForAccess(visit(ctx.expression(0)));
        ArrayType array = (ArrayType) base.type();
        Value index = value(ctx.expression(1));
        return elementAddress(base, array.element(), index.typed());
    }

    @Override
    public Operand visitMember(Splc.MemberContext ctx) {
        Address base = addressForAccess(visit(ctx.expression()));
        Field field = structFields.get(base.type()).get(ctx.Identifier().getText());
        return elementAddress(base, field.type(), "i32 " + field.index());
    }

    // 函数调用。实参从左到右求值，形参类型决定传值还是传地址。
    @Override
    public Operand visitCall(Splc.CallContext ctx) {
        String name = ctx.Identifier().getText();
        Function function = functions.get(name);
        if (function == null) {
            throw new IllegalArgumentException("Unknown function " + name);
        }
        StringJoiner arguments = new StringJoiner(", ");
        if (ctx.argumentList() != null) {
            List<Splc.ExpressionContext> expressions = ctx.argumentList().expression();
            for (int index = 0; index < expressions.size(); index++) {
                Splc.ExpressionContext expression = expressions.get(index);
                Type parameterType = function.parameterTypes().get(index);
                if (parameterType instanceof ArrayType) {
                    arguments.add(addressForAccess(visit(expression)).typed());
                } else {
                    arguments.add(value(expression).typed());
                }
            }
        }
        Type returnType = function.returnType();
        return new Value(returnType, result("call " + returnType.llvm() + " " + function.symbol()
            + "(" + arguments + ")"));
    }

    // 整数运算。幂运算调用运行时，比较和逻辑非的结果转换为 SPL 整数 0 或 1。
    @Override
    public Operand visitUnary(Splc.UnaryContext ctx) {
        Value operand = value(ctx.expression());
        return switch (ctx.op.getType()) {
            case Splc.PLUS -> operand;
            case Splc.MINUS -> new Value(INT, result("sub i32 0, " + operand.ir()));
            case Splc.NOT -> booleanToInt(result("icmp eq " + operand.typed() + ", 0"));
            default -> throw new IllegalArgumentException("Unknown unary operator " + ctx.op.getText());
        };
    }

    @Override
    public Operand visitBinary(Splc.BinaryContext ctx) {
        Value left = value(ctx.expression(0));
        Value right = value(ctx.expression(1));
        int operator = ctx.op.getType();
        if (operator == Splc.POW) {
            return new Value(INT, result("call i32 @__spl_pow(" + left.typed() + ", " + right.typed() + ")"));
        }
        String opcode = switch (operator) {
            case Splc.PLUS -> "add";
            case Splc.MINUS -> "sub";
            case Splc.MUL -> "mul";
            case Splc.DIV -> "sdiv";
            case Splc.MOD -> "srem";
            case Splc.LT -> "icmp slt";
            case Splc.LE -> "icmp sle";
            case Splc.GT -> "icmp sgt";
            case Splc.GE -> "icmp sge";
            case Splc.EQ -> "icmp eq";
            case Splc.NEQ -> "icmp ne";
            default -> throw new IllegalArgumentException("Unknown binary operator " + ctx.op.getText());
        };
        String computed = result(opcode + " " + left.typed() + ", " + right.ir());
        return opcode.startsWith("icmp ") ? booleanToInt(computed) : new Value(INT, computed);
    }

    // 逻辑短路。只有需要时才进入右侧求值块，汇合后用 phi 选择结果。
    @Override
    public Operand visitLogical(Splc.LogicalContext ctx) {
        String left = truthValue(ctx.expression(0));
        String leftBlock = currentBlock;
        String rightBlock = label("logic.rhs");
        String merge = label("logic.end");
        boolean and = ctx.op.getType() == Splc.AND;
        conditionalBranch(left, and ? rightBlock : merge, and ? merge : rightBlock);

        startBlock(rightBlock);
        String right = truthValue(ctx.expression(1));
        // 嵌套短路可能在新块结束，phi 须引用右侧求值实际结束的块。
        String rightEnd = currentBlock;
        terminate("br label %" + merge);

        startBlock(merge);
        String flag = result("phi i1 [ " + !and + ", %" + leftBlock + " ], [ "
            + right + ", %" + rightEnd + " ]");
        return booleanToInt(flag);
    }

    private String truthValue(Splc.ExpressionContext expression) {
        return result("icmp ne " + value(expression).typed() + ", 0");
    }

    private Value booleanToInt(String flag) {
        return new Value(INT, result("zext i1 " + flag + " to i32"));
    }
}
