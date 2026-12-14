package impl;

import generated.Splc;
import generated.SplcBaseVisitor;

import java.util.ArrayDeque;
import java.util.Deque;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.Set;
import java.util.List;
import java.util.Map;
import java.util.StringJoiner;

/** 将合法的 SPL 语法树翻译为 LLVM IR。 */
public class IRGenerator extends SplcBaseVisitor<IRGenerator.Operand> {
    // 数组逐维记录长度和元素类型，结构体通过名称查找字段布局。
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

    // 表达式可以产生值、内存地址或局部整数绑定。
    sealed interface Operand permits Value, Address, LocalInt {
        Type type();
    }

    // 每次声明创建独立的绑定，所以内外层的同名变量可以分别保存值。
    private static final class LocalInt implements Operand {
        public Type type() { return INT; }
    }

    // 当前路径上每个局部整数的最新 SSA 值。数组、字段和全局量仍通过地址访问。
    private Map<LocalInt, Value> locals = new LinkedHashMap<>();
    private record Edge(String block, Map<LocalInt, Value> values) {}

    private Edge edge() {
        return new Edge(currentBlock, new LinkedHashMap<>(locals));
    }

    // 在汇合块开头，只为两个可达前驱取值不同的变量生成 phi。
    private void mergeLocals(Edge left, Edge right) {
        if (left.block() == null || right.block() == null) {
            locals = new LinkedHashMap<>(left.block() == null ? right.values() : left.values());
            return;
        }
        locals = new LinkedHashMap<>(left.values());
        locals.replaceAll((local, a) -> {
            Value b = right.values().get(local);
            if (a.equals(b)) return a;
            return new Value(INT, result("phi i32 [ " + a.ir() + ", %" + left.block()
                + " ], [ " + b.ir() + ", %" + right.block() + " ]"));
        });
    }

    // ir() 返回值的 LLVM 文本，typed() 在值前加上 LLVM 类型。
    private record Value(Type type, String ir) implements Operand {
        boolean isIntegerConstant() {
            return type == INT && !ir.startsWith("%");
        }

        String typed() {
            return type.llvm() + " " + ir;
        }
    }

    // type() 返回指向的对象类型。ir() 返回地址文本，typed() 为地址加上 ptr。
    private record Address(Type type, String ir) implements Operand {
        String typed() {
            return "ptr " + ir;
        }
    }

    private record Function(String symbol, Type returnType, List<Type> parameterTypes) {}

    // 分别缓冲模块 IR、入口块的 alloca 和函数体其余指令。
    private final StringBuilder ir = new StringBuilder();
    private final StringBuilder entryAllocations = new StringBuilder();
    private final StringBuilder body = new StringBuilder();

    // 局部变量按作用域入栈，栈顶是当前词法作用域。
    private final Map<StructType, Map<String, Field>> structFields = new HashMap<>();
    private final Map<String, Address> globals = new HashMap<>();
    private final Deque<Map<String, Operand>> scopes = new ArrayDeque<>();
    private final Map<String, Function> functions = new HashMap<>();
    private int nextTemporary;
    private int nextLabel;
    // 记录当前接收指令的基本块。发出终结指令后置空。
    private String currentBlock;

    public String generate(Splc.ProgramContext tree) {
        // 清空模块输出和符号表，初始化本次编译的状态。
        ir.setLength(0);
        structFields.clear();
        globals.clear();
        scopes.clear();
        functions.clear();
        // 从语法树根节点分派到 visitProgram，遍历完成后返回模块 IR。
        visit(tree);
        return ir.toString();
    }

    // 将一行 IR 写入模块缓冲区。
    private void emit(String line) {
        ir.append(line).append('\n');
    }

    // 将缩进后的指令追加到函数体缓冲区 body。
    private void instruction(String text) {
        body.append("  ").append(text).append('\n');
    }

    // 分配当前函数内唯一的 SSA 临时变量名，并递增编号。
    private String temporary() {
        return "%v" + nextTemporary++;
    }

    // 为指令结果分配临时变量，写出带结果的指令并返回变量名。
    private String result(String text) {
        String name = temporary();
        instruction(name + " = " + text);
        return name;
    }

    // 用前缀和递增编号生成当前函数内唯一的块标签。
    private String label(String prefix) {
        return prefix + "." + nextLabel++;
    }

    // 写出基本块标签，并把该块设为当前块。
    private void startBlock(String label) {
        body.append(label).append(":\n");
        currentBlock = label;
    }

    // 写出终结指令并将 currentBlock 置空。
    private void terminate(String text) {
        instruction(text);
        currentBlock = null;
    }

    // 当前块仍开放时追加无条件 br，返回是否生成了这条跳转。
    private boolean branchIfOpen(String target) {
        if (currentBlock == null) {
            return false;
        }
        terminate("br label %" + target);
        return true;
    }

    // 用 i1 条件和真、假目标生成 br i1，终结当前块。
    private void conditionalBranch(String flag, String whenTrue, String whenFalse) {
        terminate("br i1 " + flag + ", label %" + whenTrue + ", label %" + whenFalse);
    }

    // 递归访问表达式，直接返回 Value 或用 load 将 Address 转成 Value。
    private Value value(Splc.ExpressionContext expression) {
        Operand operand = visit(expression);
        if (operand instanceof Address address) {
            return new Value(address.type(), result("load " + address.type().llvm() + ", " + address.typed()));
        }
        if (operand instanceof LocalInt local) return locals.get(local);
        return (Value) operand;
    }

    // 将指定类型的 alloca 放入入口块缓冲区，返回分配得到的 Address。
    private Address allocate(Type type) {
        String name = temporary();
        entryAllocations.append("  ").append(name).append(" = alloca ").append(type.llvm()).append('\n');
        return new Address(type, name);
    }

    // 生成 store，将带类型的值写入指定地址。
    private void store(Value value, Address address) {
        instruction("store " + value.typed() + ", " + address.typed());
    }

    // 复用已有地址，或将按值产生的复合对象存入临时槽后返回地址。
    private Address addressForAccess(Operand operand) {
        if (operand instanceof Address address) {
            return address;
        }
        Value value = (Value) operand;
        Address address = allocate(value.type());
        store(value, address);
        return address;
    }

    // 生成 GEP，首个下标 0 从当前复合对象起算，第二个下标选择元素或字段。
    // 返回带子对象类型的地址，供后续 load 或 store 使用。
    private Address elementAddress(Address base, Type element, String index) {
        String pointer = result("getelementptr " + base.type().llvm() + ", " + base.typed() + ", i32 0, " + index);
        return new Address(element, pointer);
    }

    // 从语法节点取得 int 或具名结构体类型。
    private Type baseType(Splc.TypeContext ctx) {
        return ctx.INT() != null ? INT : new StructType(ctx.Identifier().getText());
    }

    // 从变量声明取得基础类型和数组维度，构造完整类型。
    private Type declaredType(Splc.VariableDeclContext ctx) {
        Type type = baseType(ctx.type());
        List<Splc.ArrayDimensionContext> dimensions = ctx.arrayDimension();
        // 从最内层维度开始逐层包装元素类型。
        for (int index = dimensions.size() - 1; index >= 0; index--) {
            long length = Long.parseLong(dimensions.get(index).Number().getText());
            type = new ArrayType(length, type);
        }
        return type;
    }

    @Override
    public Operand visitProgram(Splc.ProgramContext ctx) {
        // 声明 read、write 和 __spl_pow（整数幂运算），函数实现由 runtime.c 提供。
        declareBuiltin("read", List.of());
        declareBuiltin("write", List.of(INT));
        emit("declare i32 @__spl_pow(i32, i32)");
        emit("");
        // 第一轮处理结构体和全局变量，建立字段表和全局变量表。
        for (Splc.GlobalDefContext definition : ctx.globalDef()) {
            if (definition.functionDef() == null) {
                visit(definition);
            }
        }
        // 第二轮按源码顺序访问函数定义并翻译函数体。
        for (Splc.GlobalDefContext definition : ctx.globalDef()) {
            if (definition.functionDef() != null) {
                visit(definition.functionDef());
            }
        }
        return null;
    }

    // 写出内建函数的 declare，并登记签名供 visitCall() 查找。
    private void declareBuiltin(String name, List<Type> parameterTypes) {
        Function function = new Function("@" + name, INT, parameterTypes);
        functions.put(name, function);
        String types = String.join(", ", parameterTypes.stream().map(Type::llvmParameter).toList());
        emit("declare " + function.returnType().llvm() + " " + function.symbol() + "(" + types + ")");
    }

    @Override
    public Operand visitFunctionDef(Splc.FunctionDefContext ctx) {
        // 读取函数名、参数列表和返回类型，组成函数签名。
        List<Splc.ParameterContext> parameters = ctx.parameterList() == null
            ? List.of()
            : ctx.parameterList().parameter();
        String name = ctx.Identifier().getText();
        // main0 使用运行时约定的入口符号，其余函数加上 @fn. 前缀。
        boolean isEntry = name.equals("main0");
        String symbol = isEntry ? "@main0" : "@fn." + name;
        List<Type> parameterTypes = parameters.stream()
            .map(parameter -> declaredType(parameter.variableDecl()))
            .toList();
        Function function = new Function(symbol, baseType(ctx.type()), parameterTypes);
        // 登记当前函数签名，让函数体能调用自身以及此前已登记的函数。
        functions.put(name, function);

        // 重置临时变量编号、基本块编号和输出缓冲区。
        nextTemporary = 0;
        nextLabel = 0;
        entryAllocations.setLength(0);
        body.setLength(0);
        // 将 entry 设为当前块，并压入函数作用域。
        locals = new LinkedHashMap<>();
        currentBlock = "entry";
        scopes.push(new HashMap<>());

        // 遍历参数，构建带类型和 %argN 名称的 LLVM 形参列表。
        StringJoiner formals = new StringJoiner(", ");
        for (int index = 0; index < parameters.size(); index++) {
            Type type = parameterTypes.get(index);
            String incoming = "%arg" + index;
            String parameterName = parameters.get(index).variableDecl().Identifier().getText();
            formals.add(type.llvmParameter() + " " + incoming);
            if (type instanceof ArrayType) {
                scopes.peek().put(parameterName, new Address(type, incoming));
            } else {
                Operand binding = declareLocal(parameterName, type);
                assign(binding, new Value(type, incoming));
            }
        }
        // 逐条翻译函数体语句，最外层语句与形参共用作用域。
        emitStatements(ctx.block());
        // 退出函数作用域，当前块仍开放时补上返回零值的 ret。
        scopes.pop();
        if (currentBlock != null) {
            terminate("ret " + function.returnType().llvm() + " zeroinitializer");
        }

        // 拼接 define 函数头、entry 中的内存分配指令和函数体。
        String linkage = isEntry ? "" : "internal ";
        emit("define " + linkage + function.returnType().llvm() + " " + symbol + "(" + formals + ") {");
        emit("entry:");
        ir.append(entryAllocations).append(body);
        emit("}");
        emit("");
        return null;
    }

    @Override
    public Operand visitStructDef(Splc.StructDefContext ctx) {
        // 根据声明中的名称构造结构体类型，并准备收集字段。
        StructType type = new StructType(ctx.Identifier().getText());
        Map<String, Field> fields = new HashMap<>();
        StringJoiner members = new StringJoiner(", ");
        // 按声明顺序登记字段类型，用插入前的 fields.size() 作为字段编号。
        for (Splc.FieldDefContext definition : ctx.fieldDef()) {
            Splc.VariableDeclContext declaration = definition.variableDecl();
            Type fieldType = declaredType(declaration);
            fields.put(declaration.Identifier().getText(), new Field(fields.size(), fieldType));
            members.add(fieldType.llvm());
        }
        // 保存字段布局，并按成员类型列表输出 LLVM 结构体类型定义。
        structFields.put(type, fields);
        emit(type.llvm() + " = type { " + members + " }");
        return null;
    }

    @Override
    public Operand visitGlobalVarDef(Splc.GlobalVarDefContext ctx) {
        // 读取全局变量的名称和类型，构造对应的模块地址。
        String name = ctx.variableDecl().Identifier().getText();
        Address address = new Address(declaredType(ctx.variableDecl()), "@global." + name);
        // 将地址登记到全局变量表，供变量引用时查找。
        globals.put(name, address);
        // 输出全局变量定义，用 zeroinitializer 初始化。
        emit(address.ir() + " = internal global " + address.type().llvm() + " zeroinitializer");
        return null;
    }

    @Override
    public Operand visitBlock(Splc.BlockContext ctx) {
        // 压入块作用域，允许内层声明遮蔽外层的同名变量。
        scopes.push(new HashMap<>());
        // 翻译当前块内的语句。
        emitStatements(ctx);
        // 退出作用域后，分支汇合只需考虑外层仍然存活的变量。
        for (Operand binding : scopes.pop().values()) {
            if (binding instanceof LocalInt local) locals.remove(local);
        }
        return null;
    }

    private void emitStatements(Splc.BlockContext ctx) {
        // 按源码顺序遍历语句。
        for (Splc.StatementContext statement : ctx.statement()) {
            // 当前基本块已经终结时停止遍历。
            if (currentBlock == null) {
                break;
            }
            // 由 Visitor 分派到对应的语句翻译方法。
            visit(statement);
        }
    }

    private Operand declareLocal(String name, Type type) {
        Operand binding = type == INT ? new LocalInt() : allocate(type);
        scopes.peek().put(name, binding);
        if (binding instanceof LocalInt local) locals.put(local, new Value(INT, "0"));
        return binding;
    }

    private void assign(Operand destination, Value value) {
        if (destination instanceof LocalInt local) locals.put(local, value);
        else store(value, (Address) destination);
    }

    @Override
    public Operand visitLocalVarDef(Splc.LocalVarDefContext ctx) {
        Type type = declaredType(ctx.variableDecl());
        Operand binding = declareLocal(ctx.variableDecl().Identifier().getText(), type);
        Value initial = ctx.expression() == null
            ? new Value(type, type == INT ? "0" : "zeroinitializer")
            : value(ctx.expression());
        assign(binding, initial);
        return null;
    }

    // 访问表达式以生成调用或赋值等指令，丢弃结果。
    @Override
    public Operand visitExpressionStatement(Splc.ExpressionStatementContext ctx) {
        visit(ctx.expression());
        return null;
    }

    @Override
    public Operand visitReturnStatement(Splc.ReturnStatementContext ctx) {
        // 求返回表达式的值，生成 ret 并终结当前基本块。
        terminate("ret " + value(ctx.expression()).typed());
        return null;
    }

    @Override
    public Operand visitIfStatement(Splc.IfStatementContext ctx) {
        // 求条件表达式的值并转换为 i1。
        String condition = truthValue(ctx.expression());
        // 准备分支和汇合块标签。省略 else 时，假分支直接指向汇合块。
        String thenBlock = label("if.then");
        String merge = label("if.end");
        boolean hasElse = ctx.block().size() == 2;
        String elseBlock = hasElse ? label("if.else") : merge;
        // 生成条件跳转，结束当前基本块。
        Edge before = edge();
        conditionalBranch(condition, thenBlock, elseBlock);

        // 开始基本块，并更新currentBlock，翻译分支。
        startBlock(thenBlock);
        visit(ctx.block(0));
        Edge thenEnd = edge();
        Edge elseEnd = before;
        boolean thenFallsThrough = branchIfOpen(merge);

        // 有 else 时翻译假分支，并在该分支仍开放时跳到汇合块。
        if (hasElse) {
            locals = new LinkedHashMap<>(before.values());
            startBlock(elseBlock);
            visit(ctx.block(1));
            elseEnd = edge();
            boolean elseFallsThrough = branchIfOpen(merge);
            // 两个分支均已终结时，省略没有前驱的汇合块。
            if (!thenFallsThrough && !elseFallsThrough) {
                return null;
            }
        }
        // 开启汇合块，接着翻译 if 后的语句。
        startBlock(merge);
        mergeLocals(thenEnd, elseEnd);
        return null;
    }

    // 循环头只需合并可能被赋值的外层变量。误匹配内层同名变量至多增加一个 phi。
    private Set<LocalInt> loopAssignments(Splc.WhileStatementContext loop) {
        Set<LocalInt> assigned = new LinkedHashSet<>();
        new SplcBaseVisitor<Void>() {
            @Override
            public Void visitAssignment(Splc.AssignmentContext ctx) {
                Splc.ExpressionContext lhs = ctx.expression(0);
                while (lhs instanceof Splc.ParenthesizedContext parens) lhs = parens.expression();
                if (lhs instanceof Splc.VariableContext var
                        && lookup(var.Identifier().getText()) instanceof LocalInt local) {
                    assigned.add(local);
                }
                return visitChildren(ctx);
            }
        }.visit(loop);
        return assigned;
    }

    @Override
    public Operand visitWhileStatement(Splc.WhileStatementContext ctx) {
        String loop = label("while.body");
        String exit = label("while.end");
        // 入口先检查一次，保留零次迭代。后续检查放在循环尾，减少热路径上的块间跳转。
        String firstTest = truthValue(ctx.expression());
        Edge entry = edge();
        conditionalBranch(firstTest, loop, exit);

        startBlock(loop);
        // 先预留循环携带值的结果名，循环尾生成完后再补齐 phi 的回边。
        int headerPosition = body.length();
        Map<LocalInt, String> phis = new LinkedHashMap<>();
        for (LocalInt local : loopAssignments(ctx)) {
            String name = temporary();
            phis.put(local, name);
            locals.put(local, new Value(INT, name));
        }
        visit(ctx.block());
        // return 已终结的路径没有下一轮检查，也不是退出块的前驱。
        String nextTest = currentBlock == null ? null : truthValue(ctx.expression());
        Edge back = edge();
        if (nextTest != null) conditionalBranch(nextTest, loop, exit);
        StringBuilder header = new StringBuilder();
        phis.forEach((local, name) -> {
            header.append("  ").append(name).append(" = phi i32 [ ")
                .append(entry.values().get(local).ir()).append(", %").append(entry.block()).append(" ]");
            if (back.block() != null) {
                header.append(", [ ").append(back.values().get(local).ir())
                    .append(", %").append(back.block()).append(" ]");
            }
            header.append('\n');
        });
        body.insert(headerPosition, header);
        // 开启退出块，接着翻译循环后的语句。
        startBlock(exit);
        mergeLocals(entry, back);
        return null;
    }

    // 将整数文本包装为 i32 常量 Value。
    @Override
    public Operand visitIntegerLiteral(Splc.IntegerLiteralContext ctx) {
        return integer(new java.math.BigInteger(ctx.Number().getText()).intValue());
    }

    // 直接返回括号内表达式的 Operand，保留原有的值或地址。
    @Override
    public Operand visitParenthesized(Splc.ParenthesizedContext ctx) {
        return visit(ctx.expression());
    }

    @Override
    public Operand visitVariable(Splc.VariableContext ctx) {
        Operand variable = lookup(ctx.Identifier().getText());
        if (variable == null) throw new IllegalArgumentException("Unknown variable " + ctx.getText());
        return variable;
    }

    private Operand lookup(String name) {
        for (Map<String, Operand> scope : scopes) {
            Operand variable = scope.get(name);
            if (variable != null) return variable;
        }
        // 局部查找未命中时，查全局变量表并返回其地址。
        return globals.get(name);
    }

    @Override
    public Operand visitAssignment(Splc.AssignmentContext ctx) {
        // 先解析左值，再计算右侧，保留数组下标等表达式的副作用。
        Operand destination = visit(ctx.expression(0));
        // 求右侧表达式的值，遇到地址时由 value() 加载。
        Value assigned = value(ctx.expression(1));
        // 将结果写入目标地址，并返回写入的值。
        assign(destination, assigned);
        return assigned;
    }

    @Override
    public Operand visitIndex(Splc.IndexContext ctx) {
        // 递归取得基址。多维访问会先算出内部下标表达式指向的子数组地址。
        Address base = addressForAccess(visit(ctx.expression(0)));
        // 从基址取得数组类型，element() 给出这一维的元素类型。
        ArrayType array = (ArrayType) base.type();
        // 计算这一维的下标值。
        Value index = value(ctx.expression(1));
        // 用 GEP 计算并返回元素地址。
        return elementAddress(base, array.element(), index.typed());
    }

    @Override
    public Operand visitMember(Splc.MemberContext ctx) {
        // 取得被访问的结构体对象的存储地址。
        Address base = addressForAccess(visit(ctx.expression()));
        // 根据结构体类型和字段名查找字段类型及编号。
        Field field = structFields.get(base.type()).get(ctx.Identifier().getText());
        // 用字段编号作为常量下标，通过 GEP 计算字段地址。
        return elementAddress(base, field.type(), "i32 " + field.index());
    }

    @Override
    public Operand visitCall(Splc.CallContext ctx) {
        // 按被调用函数名从 functions 查找已登记的签名。
        String name = ctx.Identifier().getText();
        Function function = functions.get(name);
        if (function == null) {
            throw new IllegalArgumentException("Unknown function " + name);
        }
        // 用 StringJoiner 按逗号拼接带类型的实参文本。
        StringJoiner arguments = new StringJoiner(", ");
        if (ctx.argumentList() != null) {
            List<Splc.ExpressionContext> expressions = ctx.argumentList().expression();
            // 按源码顺序遍历实参，并取同一位置的形参类型。
            for (int index = 0; index < expressions.size(); index++) {
                Splc.ExpressionContext expression = expressions.get(index);
                Type parameterType = function.parameterTypes().get(index);
                // 数组按 ptr 传入地址，整数和结构体按值传递。
                if (parameterType instanceof ArrayType) {
                    arguments.add(addressForAccess(visit(expression)).typed());
                } else {
                    arguments.add(value(expression).typed());
                }
            }
        }
        // 生成 call 指令，将结果封装为带返回类型的 Value 供外层使用。
        // 自递归也走同一路径，递归发生在运行时执行 call 的时候。
        Type returnType = function.returnType();
        return new Value(returnType, result("call " + returnType.llvm() + " " + function.symbol()
            + "(" + arguments + ")"));
    }

    @Override
    public Operand visitUnary(Splc.UnaryContext ctx) {
        Value operand = value(ctx.expression());
        if (operand.isIntegerConstant()) {
            int n = Integer.parseInt(operand.ir());
            return switch (ctx.op.getType()) {
                case Splc.MINUS -> integer(-n);
                case Splc.NOT -> integer(n == 0 ? 1 : 0);
                default -> operand;
            };
        }
        // 正号沿用原值，负号用 sub 从零减去操作数，逻辑非用 icmp eq 判零后转为 i32。
        return switch (ctx.op.getType()) {
            case Splc.PLUS -> operand;
            case Splc.MINUS -> new Value(INT, result("sub i32 0, " + operand.ir()));
            case Splc.NOT -> booleanToInt(result("icmp eq " + operand.typed() + ", 0"));
            default -> throw new IllegalArgumentException("Unknown unary operator " + ctx.op.getText());
        };
    }

    @Override
    public Operand visitBinary(Splc.BinaryContext ctx) {
        // 递归求左右操作数，先生成子表达式的指令。
        Value left = value(ctx.expression(0));
        Value right = value(ctx.expression(1));
        // 从语法节点的 op token 取得运算符类型。
        int operator = ctx.op.getType();
        String predicate = comparison(operator);
        if (predicate != null) return booleanToInt(compare(predicate, left, right));
        // 两个操作数均已按顺序求值。简化结果不会跳过调用或赋值。
        if (left.isIntegerConstant() && right.isIntegerConstant()) {
            int a = Integer.parseInt(left.ir());
            int b = Integer.parseInt(right.ir());
            switch (operator) {
                case Splc.PLUS: return integer(a + b);
                case Splc.MINUS: return integer(a - b);
                case Splc.MUL: return integer(a * b);
                case Splc.DIV, Splc.MOD:
                    if (b != 0 && !(a == Integer.MIN_VALUE && b == -1))
                        return integer(operator == Splc.DIV ? a / b : a % b);
            }
        }
        if (right.ir().equals("0") && (operator == Splc.PLUS || operator == Splc.MINUS)) return left;
        if (right.ir().equals("1") && (operator == Splc.MUL || operator == Splc.DIV)) return left;
        if (operator == Splc.POW) {
            // 与 runtime 的整数幂约定一致，包括 0^0 == 1。
            return switch (right.ir()) {
                case "0" -> integer(1);
                case "1" -> left;
                case "2" -> new Value(INT, result("mul " + left.typed() + ", " + left.ir()));
                default -> new Value(INT, result("call i32 @__spl_pow(" + left.typed() + ", " + right.typed() + ")"));
            };
        }
        String opcode = switch (operator) {
            case Splc.PLUS -> "add";
            case Splc.MINUS -> "sub";
            case Splc.MUL -> "mul";
            case Splc.DIV -> "sdiv";
            case Splc.MOD -> "srem";
            default -> throw new IllegalArgumentException("Unknown binary operator " + ctx.op.getText());
        };
        // 生成指令。左右操作数共用一种类型，类型只在左操作数前写一次。
        return new Value(INT, result(opcode + " " + left.typed() + ", " + right.ir()));
    }

    private static Value integer(int n) {
        return new Value(INT, Integer.toString(n));
    }

    private static String comparison(int operator) {
        return switch (operator) {
            case Splc.LT -> "slt";
            case Splc.LE -> "sle";
            case Splc.GT -> "sgt";
            case Splc.GE -> "sge";
            case Splc.EQ -> "eq";
            case Splc.NEQ -> "ne";
            default -> null;
        };
    }

    private String compare(String predicate, Value left, Value right) {
        return result("icmp " + predicate + " " + left.typed() + ", " + right.ir());
    }

    @Override
    public Operand visitLogical(Splc.LogicalContext ctx) {
        // 求左侧的 i1 值，并记录左侧求值结束时所在的块。
        String left = truthValue(ctx.expression(0));
        Edge leftEnd = edge();
        // 为右侧求值入口和结果汇合块分配标签。
        String rightBlock = label("logic.rhs");
        String merge = label("logic.end");
        // && 左侧为假或 || 左侧为真时直接到汇合块，其余情况进入右侧块。
        boolean and = ctx.op.getType() == Splc.AND;
        conditionalBranch(left, and ? rightBlock : merge, and ? merge : rightBlock);

        // 开启右侧块，翻译右侧表达式并取 i1 结果。
        startBlock(rightBlock);
        String right = truthValue(ctx.expression(1));
        // 嵌套短路可能在另一块算完。记录实际跳往汇合块的前驱 rightEnd。
        Edge rightEnd = edge();
        terminate("br label %" + merge);

        // 在汇合块生成 phi。短路边取常量（&& 为 false，|| 为 true），右侧前驱边取计算结果。
        startBlock(merge);
        mergeLocals(leftEnd, rightEnd);
        String flag = result("phi i1 [ " + !and + ", %" + leftEnd.block() + " ], [ "
            + right + ", %" + rightEnd.block() + " ]");
        // 将 phi 的布尔结果转换为 SPL 的 i32。
        return booleanToInt(flag);
    }

    // 条件位置直接使用比较产生的 i1；普通整数则与零比较。
    private String truthValue(Splc.ExpressionContext expression) {
        while (expression instanceof Splc.ParenthesizedContext p) expression = p.expression();
        if (expression instanceof Splc.BinaryContext binary) {
            String predicate = comparison(binary.op.getType());
            if (predicate != null)
                return compare(predicate, value(binary.expression(0)), value(binary.expression(1)));
        }
        return compare("ne", value(expression), integer(0));
    }

    // 用 zext 将 i1 扩展为 i32，返回表示 0 或 1 的 Value。
    private Value booleanToInt(String flag) {
        return new Value(INT, result("zext i1 " + flag + " to i32"));
    }
}
