package impl;
import generated.Splc;
import generated.SplcBaseVisitor;
/** Student-controlled implementation. The Visitor and StringBuilder are optional. */
public class IRGenerator extends SplcBaseVisitor<Void> {
    // OPTIONAL: you may remove, replace, or split this buffer.
    private final StringBuilder ir = new StringBuilder();
    protected void emit(String line) { ir.append(line).append('\n'); }
    /** The ONLY required interface for the fixed framework. */
    public String generate(Splc.ProgramContext tree) {
        ir.setLength(0);
        visit(tree);
        return ir.toString();
    }
    @Override public Void visitProgram(Splc.ProgramContext ctx) {
        // TODO: register symbols and types; translate global declarations, then functions.
        emit("declare i32 @write(i32)");
        emit("");
        return visitChildren(ctx);
    }
    @Override public Void visitFunctionDef(Splc.FunctionDefContext ctx) {
        // TODO: LLVM IR function signature, parameters, blocks and terminators.
        if (ctx.type().INT() == null || ctx.parameterList() != null) {
            throw new UnsupportedOperationException("Expected an int function with no parameters");
        }

        String name = ctx.Identifier().getText();
        emit("define i32 @" + name + "() {");
        emit("entry:");
        visit(ctx.block());
        emit("}");
        return null;
        
    }

    @Override
    public Void visitExpressionStatement(Splc.ExpressionStatementContext ctx) {
        Splc.ExpressionContext call = ctx.expression();

        if (call.Identifier() == null
            || !call.Identifier().getText().equals("write")
            || call.argumentList() == null
            || call.argumentList().expression().size() != 1) {
        throw new UnsupportedOperationException("Expected write with one argument");
    }

    String value = integerLiteral(call.argumentList().expression(0));
    emit("  call i32 @write(i32 " + value + ")");
    return null;
}

@Override
public Void visitReturnStatement(Splc.ReturnStatementContext ctx) {
    String value = integerLiteral(ctx.expression());
    emit("  ret i32 " + value);
    return null;
}

private String integerLiteral(Splc.ExpressionContext ctx) {
    if (ctx.Number() == null) {
        throw new UnsupportedOperationException("Expected an integer literal");
    }
    return ctx.Number().getText();
}


}
