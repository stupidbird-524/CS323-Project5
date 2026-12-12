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

    // 表达式的结果可以是可直接计算的 Value，也可以是指向存储位置的 Address。
    sealed interface Operand permits Value, Address {
        Type type();
    }

    // ir() 返回值的 LLVM 文本，typed() 在值前加上 LLVM 类型。
    private record Value(Type type, String ir) implements Operand {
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
    private final Deque<Map<String, Address>> scopes = new ArrayDeque<>();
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
        currentBlock = "entry";
        scopes.push(new HashMap<>());

        // 遍历参数，构建带类型和 %argN 名称的 LLVM 形参列表。
        StringJoiner formals = new StringJoiner(", ");
        for (int index = 0; index < parameters.size(); index++) {
            Type type = parameterTypes.get(index);
            String incoming = "%arg" + index;
            String parameterName = parameters.get(index).variableDecl().Identifier().getText();
            formals.add(type.llvmParameter() + " " + incoming);
            // 数组参数绑定传入地址，整数和结构体参数用 alloca 和 store 保存到局部空间。
            Address address;
            if (type instanceof ArrayType) {
                address = new Address(type, incoming);
            } else {
                address = allocate(type);
                store(new Value(type, incoming), address);
            }
            // 将形参名称和对应地址登记到当前作用域。
            scopes.peek().put(parameterName, address);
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
        // 弹出块作用域，恢复外层绑定的可见性。
        scopes.pop();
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

    @Override
    public Operand visitLocalVarDef(Splc.LocalVarDefContext ctx) {
        // 从声明中取得变量的完整类型。
        Type type = declaredType(ctx.variableDecl());
        // 用 alloca 为变量分配局部空间。
        Address address = allocate(type);
        // 将变量名称与地址登记到最内层作用域。
        scopes.peek().put(ctx.variableDecl().Identifier().getText(), address);
        // 计算初始化值，缺省时使用该类型的 zeroinitializer。
        Value initial = ctx.expression() == null
            ? new Value(type, "zeroinitializer")
            : value(ctx.expression());
        // 在声明处生成 store，每次执行到声明时都会重新初始化。
        store(initial, address);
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
        conditionalBranch(condition, thenBlock, elseBlock);

        // 开始基本块，并更新currentBlock，翻译分支。
        startBlock(thenBlock);
        visit(ctx.block(0));
        boolean thenFallsThrough = branchIfOpen(merge);

        // 有 else 时翻译假分支，并在该分支仍开放时跳到汇合块。
        if (hasElse) {
            startBlock(elseBlock);
            visit(ctx.block(1));
            boolean elseFallsThrough = branchIfOpen(merge);
            // 两个分支均已终结时，省略没有前驱的汇合块。
            if (!thenFallsThrough && !elseFallsThrough) {
                return null;
            }
        }
        // 开启汇合块，接着翻译 if 后的语句。
        startBlock(merge);
        return null;
    }

    @Override
    public Operand visitWhileStatement(Splc.WhileStatementContext ctx) {
        // 为条件检查、循环体和退出块分配标签。
        String check = label("while.check");
        String loop = label("while.body");
        String exit = label("while.end");
        // 进入循环时先跳到条件检查块。
        terminate("br label %" + check);

        // 求值并生成条件跳转，为真进入循环体，为假进入退出块。
        startBlock(check);
        conditionalBranch(truthValue(ctx.expression()), loop, exit);

        // 开启循环体块并翻译其中的语句。
        startBlock(loop);
        visit(ctx.block());
        // 循环体执行完仍可继续时，回跳检查下一轮的条件。
        branchIfOpen(check);
        // 开启退出块，接着翻译循环后的语句。
        startBlock(exit);
        return null;
    }

    // 将整数文本包装为 i32 常量 Value。
    @Override
    public Operand visitIntegerLiteral(Splc.IntegerLiteralContext ctx) {
        return new Value(INT, ctx.Number().getText());
    }

    // 直接返回括号内表达式的 Operand，保留原有的值或地址。
    @Override
    public Operand visitParenthesized(Splc.ParenthesizedContext ctx) {
        return visit(ctx.expression());
    }

    @Override
    public Operand visitVariable(Splc.VariableContext ctx) {
        // 从节点取得引用的变量名。
        String name = ctx.Identifier().getText();
        // 从最内层作用域向外查找，返回第一个匹配的地址。
        for (Map<String, Address> scope : scopes) {
            Address address = scope.get(name);
            if (address != null) {
                return address;
            }
        }
        // 局部查找未命中时，查全局变量表并返回其地址。
        Address address = globals.get(name);
        if (address == null) {
            throw new IllegalArgumentException("Unknown variable " + name);
        }
        return address;
    }

    @Override
    public Operand visitAssignment(Splc.AssignmentContext ctx) {
        // 访问赋值左侧，取得变量、数组元素或字段的地址。
        Address destination = (Address) visit(ctx.expression(0));
        // 求右侧表达式的值，遇到地址时由 value() 加载。
        Value assigned = value(ctx.expression(1));
        // 将结果写入目标地址，并返回写入的值。
        store(assigned, destination);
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
        // 幂运算生成对运行时 __spl_pow 的调用。
        if (operator == Splc.POW) {
            return new Value(INT, result("call i32 @__spl_pow(" + left.typed() + ", " + right.typed() + ")"));
        }
        // 将其余运算符映射到 LLVM 算术指令或 icmp 比较指令。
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
        // 生成指令。左右操作数共用一种类型，类型只在左操作数前写一次。
        String computed = result(opcode + " " + left.typed() + ", " + right.ir());
        // 比较结果先从 i1 转为 i32，算术结果直接包装为 i32 的 Value。
        return opcode.startsWith("icmp ") ? booleanToInt(computed) : new Value(INT, computed);
    }

    @Override
    public Operand visitLogical(Splc.LogicalContext ctx) {
        // 求左侧的 i1 值，并记录左侧求值结束时所在的块。
        String left = truthValue(ctx.expression(0));
        String leftBlock = currentBlock;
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
        String rightEnd = currentBlock;
        terminate("br label %" + merge);

        // 在汇合块生成 phi。短路边取常量（&& 为 false，|| 为 true），右侧前驱边取计算结果。
        startBlock(merge);
        String flag = result("phi i1 [ " + !and + ", %" + leftBlock + " ], [ "
            + right + ", %" + rightEnd + " ]");
        // 将 phi 的布尔结果转换为 SPL 的 i32。
        return booleanToInt(flag);
    }

    // 用 icmp ne 判断表达式的 i32 值是否非零，返回 i1 结果名。
    private String truthValue(Splc.ExpressionContext expression) {
        return result("icmp ne " + value(expression).typed() + ", 0");
    }

    // 用 zext 将 i1 扩展为 i32，返回表示 0 或 1 的 Value。
    private Value booleanToInt(String flag) {
        return new Value(INT, result("zext i1 " + flag + " to i32"));
    }
}
