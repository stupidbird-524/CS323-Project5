parser grammar Splc;
options { tokenVocab=SplLexer; }

// 从 program 读取顶层定义直到 EOF，返回整棵语法树的根节点 ProgramContext。
program: globalDef* EOF;
globalDef: structDef | functionDef | globalVarDef;
structDef: STRUCT Identifier LBRACE fieldDef* RBRACE SEMI;
fieldDef: variableDecl SEMI;
globalVarDef: variableDecl SEMI;
functionDef: type Identifier LPAREN parameterList? RPAREN block;
parameterList: parameter (COMMA parameter)*;
parameter: variableDecl;
type: INT | STRUCT Identifier;
variableDecl: type Identifier arrayDimension*;
arrayDimension: LBRACK Number RBRACK;

// 花括号块可以嵌套，也是 if、else 和 while 的语句体。
block: LBRACE statement* RBRACE;
statement: block | localVarDef | ifStatement | whileStatement | returnStatement | expressionStatement;
localVarDef: variableDecl (ASSIGN expression)? SEMI;
ifStatement: IF LPAREN expression RPAREN block (ELSE block)?;
whileStatement: WHILE LPAREN expression RPAREN block;
returnStatement: RETURN expression SEMI;
expressionStatement: expression SEMI;
argumentList: expression (COMMA expression)*;

// ANTLR 用 #Binary、#Assignment、#Logical 等标签生成对应的 Context 和 Visitor 方法。
// 左递归分支按优先级从高到低排列，<assoc=right> 指定幂运算和赋值为右结合。
expression
 : Number                                         # IntegerLiteral
 | Identifier LPAREN argumentList? RPAREN         # Call
 | Identifier                                     # Variable
 | LPAREN expression RPAREN                       # Parenthesized
 | expression LBRACK expression RBRACK            # Index
 | expression DOT Identifier                      # Member
 // op= 把运算符 token 存入 ctx.op。共用标签的 Visitor 据此区分具体运算。
 | <assoc=right> expression op=POW expression      # Binary
 | op=(PLUS | MINUS | NOT) expression              # Unary
 | expression op=(MUL | DIV | MOD) expression      # Binary
 | expression op=(PLUS | MINUS) expression         # Binary
 | expression op=(LT | LE | GT | GE) expression    # Binary
 | expression op=(EQ | NEQ) expression             # Binary
 | expression op=AND expression                   # Logical
 | expression op=OR expression                    # Logical
 | <assoc=right> expression ASSIGN expression     # Assignment
 ;
