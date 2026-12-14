# Project 5 实现与答辩说明

本文按 Project 5 说明书的四个任务组织，供答辩时对照源码讲解。源码索引以 2026-12-14 当前工作区为准；修改源码后应以方法名重新定位。

**版本说明：当前 `CS323-Project5/src/main/java/impl/IRGenerator.java` 与 `CS323-Project6` 中的同名文件内容相同，且 Project5 目录中的 README 标题也是 Project 6。当前实现已经包含局部整数 SSA、phi 汇合、循环旋转和表达式简化。本文解释当前实际代码，不将其描述为历史上未经优化的 Project 5 版本。** 这些实现仍可用于说明 Project 5 的功能任务；若老师问“最初 Project 5 如何实现”，需要另外对照当时提交版本。

## 1. 先用一分钟说明整个项目

可以这样回答：

> 我们实现的是 SPL 到 LLVM IR 的代码生成器。固定框架通过 ANTLR 把 SPL 解析成语法树，然后调用我们的 `IRGenerator.generate()`。我们用 Visitor 遍历语法树，维护类型、作用域、函数签名和基本块状态，返回完整的 LLVM IR 文本。框架再用 LLVM Verifier 检查 IR，用 Clang 将 IR 和 C 运行时编译、链接，最后运行程序。

```text
SPL 源码
  → SplLexer：字符转换成 token
  → Splc：token 转换成 Parse Tree
  → IRGenerator：Parse Tree 转换成 LLVM IR 文本
  → opt-19：检查 LLVM IR
  → clang-19：将 IR 与 runtime.c 编译、链接
  → 可执行程序：C main() 调用 SPL main0()
```

这里的 Java Visitor 在编译时执行；生成的 `call`、`br`、`phi` 等指令描述的是程序运行时的行为。Visitor 不会在编译时执行 SPL 的循环或递归函数。

### 框架与实现的边界

| 文件 | 职责 | 答辩定位 |
| --- | --- | --- |
| [Splc.g4](Splc.g4#L1) | Parser 语法，表达式替代项增加标签 | 可提交的语法文件 |
| [IRGenerator.java](src/main/java/impl/IRGenerator.java#L17) | LLVM IR 生成主体 | 主要讲解的实现 |
| [Main.java](src/main/java/Main.java#L26) | 解析、调用生成器、验证、编译和执行 | 固定框架，解释调用链用 |
| [runtime.c](runtime/runtime.c#L1) | read、write、整数幂、C main | 固定运行时，不是我们用 SPL 实现的函数 |
| [Makefile](Makefile#L34) | ANTLR 生成与 Java 构建 | 构建入口 |

## 2. 四个任务的源码总索引

以下行号均指当前版本。点击方法名可跳转到源码；编辑器不支持行号链接时，可以搜索方法名。

| 任务与要求 | 源码入口 | 关键实现 |
| --- | --- | --- |
| 任务一：类型表示 | [Type / ArrayType / StructType，19–57 行](src/main/java/impl/IRGenerator.java#L19) | i32、递归数组类型、具名结构体 |
| 任务一：完整声明类型 | [baseType / declaredType，233–246 行](src/main/java/impl/IRGenerator.java#L233) | 从内向外包装数组维度 |
| 任务一：结构体布局 | [visitStructDef，339–355 行](src/main/java/impl/IRGenerator.java#L339) | 字段声明顺序转索引 |
| 任务一：全局变量 | [visitGlobalVarDef，358–367 行](src/main/java/impl/IRGenerator.java#L358) | internal global 与零初始化 |
| 任务一：局部变量 | [declareLocal / assign / visitLocalVarDef，394–415 行](src/main/java/impl/IRGenerator.java#L394) | 整数绑定或复合对象栈槽 |
| 任务一：作用域和遮蔽 | [visitBlock，370–380 行](src/main/java/impl/IRGenerator.java#L370)、[lookup，546–553 行](src/main/java/impl/IRGenerator.java#L546) | 作用域栈，由内到外查找 |
| 任务一：函数签名 | [visitFunctionDef，280–336 行](src/main/java/impl/IRGenerator.java#L280) | 先登记签名，再生成函数体 |
| 任务二：值与左值 | [Operand，60–108 行](src/main/java/impl/IRGenerator.java#L60)、[value，193–200 行](src/main/java/impl/IRGenerator.java#L193) | Value、Address、LocalInt 三类 |
| 任务二：赋值 | [visitAssignment，556–564 行](src/main/java/impl/IRGenerator.java#L556) | 求左侧目标、求右值、写入并返回右值 |
| 任务二：数组访问 | [visitIndex，567–576 行](src/main/java/impl/IRGenerator.java#L567) | 按维度递归 GEP |
| 任务二：结构体字段 | [visitMember，579–586 行](src/main/java/impl/IRGenerator.java#L579) | 用字段编号 GEP |
| 任务二：一元运算 | [visitUnary，620–637 行](src/main/java/impl/IRGenerator.java#L620) | 正负号、逻辑非及常量折叠 |
| 任务二：二元运算 | [visitBinary，640–682 行](src/main/java/impl/IRGenerator.java#L640) | 算术、比较、幂与简化 |
| 任务二：逻辑短路 | [visitLogical，705–730 行](src/main/java/impl/IRGenerator.java#L705) | 条件分支、局部变量汇合、逻辑结果 phi |
| 任务二：条件转换 | [truthValue / booleanToInt，733–746 行](src/main/java/impl/IRGenerator.java#L733) | 条件用 i1，表达式结果用 i32 |
| 任务三：基本块状态 | [startBlock / terminate / branchIfOpen，167–190 行](src/main/java/impl/IRGenerator.java#L167) | 防止 terminator 后继续写指令 |
| 任务三：if / else | [visitIfStatement，432–467 行](src/main/java/impl/IRGenerator.java#L432) | 按真实可达前驱汇合 |
| 任务三：while | [loopAssignments / visitWhileStatement，470–525 行](src/main/java/impl/IRGenerator.java#L470) | 入口检查、循环体 phi、循环尾检查 |
| 任务三：return | [visitReturnStatement，425–429 行](src/main/java/impl/IRGenerator.java#L425)、[emitStatements，382–392 行](src/main/java/impl/IRGenerator.java#L382) | ret 终结路径，停止后续不可达语句 |
| 任务四：函数定义及参数 | [visitFunctionDef，280–336 行](src/main/java/impl/IRGenerator.java#L280) | define、参数绑定、返回类型 |
| 任务四：函数调用及递归 | [visitCall，589–617 行](src/main/java/impl/IRGenerator.java#L589) | 依据签名按序生成实参和 call |
| 任务四：运行时声明 | [visitProgram / declareBuiltin，250–277 行](src/main/java/impl/IRGenerator.java#L250) | read、write、__spl_pow 的 declare |
| 任务四：运行时具体实现 | [runtime.c，3–7 行](runtime/runtime.c#L3) | 输入、输出、快速幂和 main0 衔接 |
| 模块输出与编译 | [generate，127–137 行](src/main/java/impl/IRGenerator.java#L127)、[Main.compile，153–180 行](src/main/java/Main.java#L153) | 返回模块字符串，验证并链接 |

## 3. 读代码前先理解的数据结构

### 3.1 类型与操作数

`Type.llvm()` 返回 LLVM 类型文本：整数是 `i32`，数组是 `[长度 x 元素类型]`，结构体是 `%struct.名字`。数组参数的 `llvmParameter()` 特别返回 `ptr`。

`Operand` 是 Visitor 的返回类型，有三种形式：

| 类型 | 表达的含义 | 读取时 | 赋值时 |
| --- | --- | --- | --- |
| `Value(type, ir)` | 已得到的值，例如 `3`、`%v2` | 直接使用 | 不是普通赋值目标 |
| `Address(type, ir)` | 对象地址；type 是所指对象的类型 | `load` | `store` |
| `LocalInt` | 某次局部整数声明的身份 | 从 `locals` 取当前 SSA 值 | 更新 `locals` |

关键区别：`Address` 记录的是对象类型，地址本身写进 LLVM 指令时用 `ptr`。`LocalInt` 对象也不是运行时变量，而是编译器区分不同声明的标识。

### 3.2 符号表和输出缓冲区

源码位置：[118 行](src/main/java/impl/IRGenerator.java#L118)、[113 行](src/main/java/impl/IRGenerator.java#L113)。

- `structFields`：结构体类型 → 字段名 → 字段索引及类型。
- `globals`：全局变量名 → 地址。
- `scopes`：作用域栈，每层保存名称绑定。
- `functions`：函数名 → LLVM 符号、返回类型、参数类型。
- `locals`：局部整数声明身份 → 当前路径的 SSA 值。
- `ir`：模块输出；`entryAllocations`：入口块 alloca；`body`：函数体。
- `currentBlock`：当前可接收指令的块名；`null` 表示路径已经终结。

把 alloca 单独缓存，可以在遍历到深层语句时申请空间，最终仍把分配指令统一放到函数入口。运行时初始化和赋值仍留在相应执行位置。

## 4. 任务一：声明、类型与作用域

### 4.1 结构体与全局变量

`visitStructDef` 按源码顺序处理字段，用插入前的 `fields.size()` 分配编号。字段表虽然是 HashMap，但字段编号和 LLVM 类型列表都在顺序遍历时确定，因此不依赖 HashMap 的迭代顺序。

例如：

```spl
struct Point { int x; int y; };
struct Point origin;
```

生成的类型及全局对象形如：

```llvm
%struct.Point = type { i32, i32 }
@global.origin = internal global %struct.Point zeroinitializer
```

`declaredType` 从最后一维向前包装：`int a[2][3]` 先得到 `[3 x i32]`，再得到 `[2 x [3 x i32]]`。这样每次下标访问都知道下一层元素的完整类型。

**老师可能问：为什么不能把所有数组都只记成 ptr？**

> ptr 本身不含维度信息。计算 GEP 和处理下一次下标时仍要知道元素类型与尺寸，所以内部类型信息必须保留，只有函数参数在 LLVM 接口上使用 ptr。

### 4.2 局部变量与遮蔽

`visitBlock` 入栈新符号表，退出时出栈并从 `locals` 移除这个块声明的局部整数。`lookup` 从栈顶向外查找，最后查全局变量。

```spl
int x = 1;
{ int x = 2; write(x); }
write(x);
```

两次声明产生不同的 `LocalInt` 对象，因此内部 `x` 的赋值不会覆盖外部 `x`，输出依次为 2 和 1。

**当前实现中，局部整数不使用 alloca/load/store。** `declareLocal` 对整数创建 `LocalInt`，其他类型调用 `allocate`。局部声明没有显式初始化时，当前实现初始化为 0 或聚合零值。全局整数、数组元素和结构体字段仍通过地址读写。

### 4.3 函数签名与可见性

`visitProgram` 第一遍处理结构体和全局变量，第二遍按源码顺序生成函数。`visitFunctionDef` 在处理函数体前登记当前函数，因此当前函数可调用自身及此前定义的函数，符合说明书的函数可见性要求；不是预先登记所有函数。

## 5. 任务二：表达式代码生成

### 5.1 语法树如何分派到方法

源码：[Splc.g4 的 expression 规则，29–46 行](Splc.g4#L29)。

`#Binary`、`#Call` 等 Alternative Label 让 ANTLR 生成相应 Context 和 Visitor 方法。`op=` 把运算符存入 `ctx.op`，同一个 `visitBinary` 可以识别加减乘除等不同运算。幂和赋值通过 `<assoc=right>` 保持右结合，例如 `2^3^2` 是 `2^(3^2)`。

语句规则没有额外标签；默认 Visitor 会继续访问其子节点，最终进入 `visitIfStatement` 等覆盖方法。

### 5.2 左值、右值与赋值顺序

`visitVariable` 只查绑定，不立即 load。需要数值时，`value()` 才根据 Operand 类型选择 load、查 SSA 表或直接返回值。

对于 `a[i] = b + 1`：

1. `visitAssignment` 先访问左侧，通过 `visitIndex` 计算元素地址，也先执行下标中的副作用。
2. 再通过 `value()` 求右侧值。
3. `assign()` 根据目标类型更新 SSA 表或发出 store。
4. 返回被赋的值，供外层表达式使用。

因此 `a = b = 3` 可以工作：语法右结合，内部赋值返回 3，外部赋值继续使用这个结果。

结构体整体赋值也走这一通路：从源地址 load 整个结构体值，再 store 到目标对象。数组不是合法的整体赋值目标，本实现面向合法 SPL 输入，不在此重复做完整语义检查。

### 5.3 数组和字段地址

`elementAddress()` 统一生成：

```llvm
%element = getelementptr [3 x i32], ptr %array, i32 0, i32 %index
```

首个 0 表示从当前指针所指的聚合对象开始，后一个下标选择对象内部元素。GEP 只计算地址，不会读取元素，也不做运行时越界检查。

二维 `a[i][j]` 递归调用 `visitIndex`：先取第 i 个子数组地址，再对这个子数组取第 j 个元素地址。`p.y` 则查字段表获得 y 的固定索引，用 GEP 得到字段地址。

`addressForAccess` 处理临时结构体值：例如函数按值返回结构体后访问其字段，需要先把返回值存入临时 alloca，再计算字段地址。

### 5.4 算术、比较与幂

| SPL 运算 | 当前实现 |
| --- | --- |
| `+ - *` | `add sub mul`，或满足条件时常量折叠 |
| `/ %` | `sdiv srem`，采用有符号整数运算 |
| 一元 `+` | 直接沿用原值 |
| 一元 `-` | 常量折叠，或 `sub i32 0, x` |
| `!` | 判等于零，转成 i32 的 0/1 |
| `< <= > >=` | `icmp slt/sle/sgt/sge` |
| `== !=` | `icmp eq/ne` |
| `^` | 指数 0、1、2 分别简化为 1、底数、一次乘法；其他情况调用 `__spl_pow` |

`visitBinary` 先按源码顺序调用 `value(left)`、`value(right)`，再做简化。因此 `read() ^ 0` 仍读取一次输入，`(x = x + 1) ^ 0` 仍完成赋值，然后结果为 1。平方复用已经计算出的底数，不会把 `read() ^ 2` 变成两次 read。

常量除法和取模只在除数非零且不是 `INT_MIN / -1` 的边界组合时折叠；这不代表编译器额外定义了这些异常算术的运行时行为。整数字面量通过 BigInteger 读取，再取 32 位 int 值。

### 5.5 为什么有 i1 和 i32

SPL 的逻辑结果仍是 int，即 i32 的 0 或 1；LLVM 的比较和条件跳转使用 i1。

普通表达式比较由 `booleanToInt()` 发出 `zext i1 ... to i32`。条件位置的 `truthValue()` 如果看到比较表达式，就直接使用 icmp 的 i1；其他整数条件则生成 `icmp ne i32 x, 0`。

### 5.6 短路求值与副作用

`visitLogical` 生成右侧块 `logic.rhs` 和汇合块 `logic.end`：

- `&&`：左侧为假直接汇合；为真才执行右侧。
- `||`：左侧为真直接汇合；为假才执行右侧。
- 汇合块用 `phi i1` 选择短路边常量或右侧计算值，再转换为 i32。
- 另外调用 `mergeLocals` 合并两条路径上的局部整数赋值结果。

例如 `0 && (x = 1)` 中，右侧的赋值 IR 可以出现在模块中，但运行时不会经过右侧块，所以赋值不发生。不能把它实现成先计算两边再执行普通 `and`。

`rightEnd` 记录右表达式实际结束的块，而不是固定使用 `logic.rhs` 标签；右表达式含嵌套短路时，其内部可能又生成多个块，phi 必须引用真正的前驱。

## 6. 任务三：语句与控制流

### 6.1 基本块和终结状态

`startBlock` 写标签并设置 `currentBlock`；`terminate` 写 br/ret 后置空；`branchIfOpen` 只对尚未终结的块补跳转。`emitStatements` 发现路径已终结就停止生成后续不可达语句。

**老师可能问：为什么遇到 return 后不能继续输出普通指令？**

> LLVM 基本块必须以终结指令结束。ret 后当前块不再有后续执行位置。我们用 currentBlock 状态约束生成过程，避免一个块出现两个 terminator 或在 ret 后追加普通指令。

### 6.2 if / else 与 SSA 汇合

`visitIfStatement` 的过程：求条件，记录条件求值后的状态 `before`，生成跳转，分别访问 then/else，记录各自实际结束块和局部值，再进入汇合块。

每个分支都从正确的入口状态开始。翻译 else 前必须恢复 `before.values()`，否则编译器可能误把 then 的赋值带到 else。

`mergeLocals` 的规则：

- 两条路径都可达且某变量的值不同：生成 `phi i32`。
- 两边值相同：直接复用该值。
- 一边已经 return：采用另一条可达路径的值，不把 return 块列为前驱。
- then 和 else 都终结：不建立无前驱的汇合块。

例如 `int x = 0; if (read()) { x = 1; } else { x = 2; } write(x);`，write 使用的就是根据实际前驱选择 1 或 2 的 phi 结果。

**phi 不是把两个值相加或比较，而是运行时按进入当前块的前驱选择一个值。** SSA 不允许对同一个 LLVM 名称多次赋值，因此路径上的多个版本需要在汇合处获得新名称。

### 6.3 while：当前实现采用入口检查和循环尾检查

不要把当前代码讲成“每轮先跳到 while.cond 块”的普通栈变量实现。实际结构是：

```text
循环之前：计算第一次条件
  假 → while.end
  真 → while.body
           开头 phi 选择入口值或上一轮回边值
           执行循环体
           计算下一次条件
             真 → while.body
             假 → while.end
```

第一次判断保证零次迭代语义。循环尾判断负责下一轮入口，因此正常执行 k 次循环体时，条件仍然执行 k+1 次。如果循环体走 return，则该路径不执行下一次条件，也不形成回边。

代码生成分为以下步骤：

1. `truthValue` 生成首次判断，`entry = edge()` 保存判断后的实际块和局部值。条件里赋值的效果也包含在快照中。
2. `loopAssignments` 扫描整个 while（条件和循环体），找出可能赋值的外层局部整数。
3. 进入循环体，先为这些整数分配 phi 结果名，用这些名字生成循环体。
4. 生成循环尾判断，记录 `back`；有可达回边时生成条件跳转。
5. 已知回边块及值后，通过 `body.insert()` 把完整 phi 文本补入循环体开头。
6. 进入退出块，通过 `mergeLocals(entry, back)` 合并首次条件为假和循环尾条件为假的路径。

为什么要回填 phi？生成循环体时已经需要使用循环携带值，但回边的真实块名和值只有生成循环体、嵌套分支和尾部条件后才知道。

`loopAssignments` 是按名字作保守扫描：内层同名变量的赋值可能把外层变量也列为候选，只会多生成不必要的 phi。真正读写通过作用域绑定解析，因此不会把内层赋值错误地写给外层对象。

### 6.4 return 与默认返回

`visitReturnStatement` 求返回值并发出带类型的 ret。函数生成结束时，若仍有开放路径，`visitFunctionDef` 补上该返回类型的 `zeroinitializer` 返回值。返回类型与表达式类型匹配的前提来自合法 SPL 输入，当前生成器不是完整的类型错误诊断器。

## 7. 任务四：函数、参数与运行时

### 7.1 函数定义、调用与递归

普通用户函数重命名为 `@fn.函数名` 并使用 `internal`；SPL 入口保留 `@main0`，供 C runtime 调用。全局变量用 `@global.` 前缀，减少不同用途符号之间的冲突。

生成函数时清空临时名编号、块编号、缓冲区和局部 SSA 状态；临时名只需在函数内部唯一。形参命名为 `%arg0`、`%arg1` 等。

`visitCall` 查函数表，按实参源码顺序求值，用签名决定传值还是传地址，然后生成 call 并把结果包装成 Value。递归不需要编译器展开函数体：函数已经在进入函数体前登记，因此调用自身也按普通 call 生成，真正递归发生在程序运行时。

### 7.2 三种参数的不同处理

| 参数 | 调用处 | 被调函数内 | 修改形参是否影响调用者 |
| --- | --- | --- | --- |
| int | 传 i32 值 | 建立独立 LocalInt，绑定 incoming 值 | 不影响调用者的整数变量 |
| struct | 传 LLVM 聚合值 | 分配本地对象，存入 incoming 聚合值 | 不影响调用者结构体对象 |
| array | 传 ptr 地址 | 直接将传入指针绑定为数组 Address | 修改元素可影响调用者数组 |

结构体按值传递不等于传指针。数组则不能在函数入口复制成独立数组，否则函数修改元素的可观察结果会改变。数组虽然传 ptr，内部绑定仍保留完整 ArrayType。

### 7.3 read、write、pow 到底由谁实现

我们的生成器只发声明和调用，不翻译 runtime.c 的函数体：

```llvm
declare i32 @read()
declare i32 @write(i32)
declare i32 @__spl_pow(i32, i32)
```

`read`、`write` 被加入 `functions`，所以 SPL 中普通函数调用的 Visitor 可直接处理。`__spl_pow` 是翻译 `^` 时使用的内部辅助函数，直接在 `visitBinary` 中生成调用，不通过普通函数表查找。

固定 C 实现的行为：read 用 scanf 读取整数，失败返回 0；write 打印整数和换行，返回 0；`__spl_pow` 用二进制快速幂，负指数返回 0，指数为 0 时返回 1。快速幂每轮按指数最低位决定是否乘入结果，再平方底数并右移指数；非负指数时复杂度为 O(log b)，无符号 32 位乘法用于表达乘法的 32 位回绕。

`Main.compile` 实际执行的命令形如：

```bash
opt-19 -passes=verify -disable-output output.ll
clang-19 -O0 output.ll runtime.c -o program
```

Clang 编译 C 时内部可以经过 LLVM IR，但这是 Clang 的工作，不是我们的 SPL 编译器的工作。链接后 runtime 和生成的用户函数位于同一个可执行程序中。运行到 `call @read` 时，是普通函数调用，不会再启动 GCC、Clang 或另一个程序。

C `main()` 调用 `main0()`；我们的生成器保留 `@main0` 名称，使链接器能把双方对应起来。

## 8. 建议现场演示的阅读路线

### 8.1 最小案例：从源码到完整模块

打开 [examples/hello.spl](examples/hello.spl)，沿以下顺序讲：

`Main.translate → generate → visitProgram → visitFunctionDef → emitStatements → visitExpressionStatement → visitCall → visitIntegerLiteral`，最后 `visitReturnStatement` 结束函数。

这个例子能解释 declare、define、call、ret 和模块缓冲区。随后打开 [examples/array.spl](examples/array.spl)，讲 allocate、GEP、load/store，避免让老师误以为所有变量都走 SSA。

### 8.2 分支与循环

打开 [examples/branch.spl](examples/branch.spl) 和 [examples/loop.spl](examples/loop.spl)，对照 `visitIfStatement`、`visitWhileStatement`。循环重点指出循环体开头的 phi、循环尾判断和退出块 phi。

[examples/ssa.spl](examples/ssa.spl) 可用于集中解释嵌套循环、条件中的赋值、短路、同名变量和循环体直接 return。它属于当前版本新增的示例，不能据此声称历史 Project 5 原始实现采用了相同优化。

### 8.3 复现命令

在 `CS323-Project5` 目录执行；ANTLR 路径按机器调整：

```bash
export ANTLR_JAR=/home/lin/documents/cs323/week7/CS323-Compilers-2026F-Labs/libs/antlr-4.13.2-complete.jar
make test
make ir SOURCE=examples/hello.spl
make ir SOURCE=examples/loop.spl
make run SOURCE=examples/branch.spl STDIN=examples/branch.stdin
```

`make ir` 会先打印构建命令；需要得到纯 IR 文件时，构建后直接运行：

```bash
java -Xmx128m -cp "target/project.jar:$ANTLR_JAR" Main --emit-ir examples/loop.spl > /tmp/p5-loop.ll
opt-19 -passes=verify -disable-output /tmp/p5-loop.ll
```

LLVM Verifier 验证类型、SSA 和控制流结构是否合法；通过验证不等于程序语义一定正确，所以还需要执行并比较输出。公开测试通过也不代表隐藏测试全部通过。

## 9. 答辩容易混淆的问题速查

| 老师的问题 | 建议回答 | 打开源码 |
| --- | --- | --- |
| 你们具体写了编译器的哪一部分？ | 重点是语法树到 LLVM IR 的生成；解析和后端执行由固定框架及工具链完成。 | generate、Main.translate |
| Visitor 返回的是什么？ | Operand，可能是值、地址或局部整数声明绑定。 | Operand、value |
| 为什么变量引用不立即 load？ | 同一个表达式可能用作赋值目标；只有求右值时才需要读取。 | visitVariable、value、visitAssignment |
| 为什么局部 int 没有 alloca？ | 当前版本直接维护 SSA 值，赋值更新编译期映射，控制流交汇用 phi。 | declareLocal、assign、mergeLocals |
| 为什么数组、全局变量还在内存里？ | 聚合元素需要地址访问，全局对象还可能被函数调用修改；当前实现保留内存语义。 | allocate、visitGlobalVarDef、elementAddress |
| phi 的输入块能随便写吗？ | 不能，必须对应实际 CFG 前驱，所以记录表达式真正结束的块。 | Edge、visitLogical |
| 条件中赋值会不会丢失？ | 条件求值后才保存状态；短路及分支按实际路径汇合。 | truthValue、edge、mergeLocals |
| 为什么循环条件生成两份？ | 入口一份保留零次迭代，循环尾一份判断下一轮；运行时求值时机和次数保持一致。 | visitWhileStatement |
| 递归会在编译时无限展开吗？ | 不会，只生成 call，递归调用栈由生成程序运行时建立。 | visitFunctionDef、visitCall |
| pow 是 LLVM 的指数指令吗？ | 不是；一般调用 C runtime 的 __spl_pow，特定常数指数当前会简化。 | visitBinary、runtime.c |
| LLVM IR 是最终机器码吗？ | 不是，是中间表示，后面由 Clang 编译并链接成可执行文件。 | Main.compile |
| 是否完成了全部错误类型检查？ | 当前实现面向合法 SPL 输入，仅对部分未知名字报错，不是完整语义诊断器。 | visitVariable、visitCall |
| 为什么代码里有 Project 6 的优化？ | 当前两个目录中的生成器相同，本文依据当前版本；历史 Project 5 提交需另行核对。 | 本文版本说明 |

## 10. 检查记录

本文的索引和解释基于当前源文件逐项核对。运行检查结果见下方记录。

2026-12-14 本机执行 `make test ANTLR_JAR=/home/lin/documents/cs323/week7/CS323-Compilers-2026F-Labs/libs/antlr-4.13.2-complete.jar`：Java/ANTLR 构建成功；测试数据协议检查成功；6 个示例和 3 份公开程序的 30 组运行全部通过，合计 **36/36**。文档的 41 个文件链接及源码行号均已检查存在。
