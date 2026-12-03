parser grammar Splc;
options { tokenVocab=SplLexer; }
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
block: LBRACE statement* RBRACE;
statement: block | localVarDef | ifStatement | whileStatement | returnStatement | expressionStatement;
localVarDef: variableDecl (ASSIGN expression)? SEMI;
ifStatement: IF LPAREN expression RPAREN block (ELSE block)?;
whileStatement: WHILE LPAREN expression RPAREN block;
returnStatement: RETURN expression SEMI;
expressionStatement: expression SEMI;
argumentList: expression (COMMA expression)*;
expression
 : Number                                         # IntegerLiteral
 | Identifier LPAREN argumentList? RPAREN         # Call
 | Identifier                                     # Variable
 | LPAREN expression RPAREN                       # Parenthesized
 | expression LBRACK expression RBRACK            # Index
 | expression DOT Identifier                      # Member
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
