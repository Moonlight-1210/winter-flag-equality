# Winter 等号分类与后续研究

2026 年 12 月 15 日，上海。以下为可复核的研究记录。优先权与同行评议均未确定。

## 主定理

[Winter 原题第 2 页](https://arxiv.org/pdf/2610.09990#page=2)的第 3 条猜想两部分已有端到端 Lean 证明。请从 [WinterClassification.lean](../Lean/WinterClassification.lean) 的三个定理读起。

| Lean 定理 | 量词和结论 |
|---|---|
| Winter.conjecture_3_ii | 在任意有限维实内积空间，对仿射张成全空间的有限凸包 $P$，$(d!)^2\operatorname{vol}(P)\operatorname{vol}((P-P)^\circ)=\mathcal F(P)$ 当且仅当 $P$ 仿射等价于某个 Hanner 多面体的非空面，允许整面。 |
| Winter.conjecture_3_i | 再设 $-P=P$，则 $\operatorname{vol}(P)\operatorname{vol}(P^\circ)=2^d\mathcal F(P)/(d!)^2$ 当且仅当 $P$ 是以原点为中心的 Hanner 多面体。 |
| Winter.extension_iff_hannerFace | 任意有限维实赋范空间的非空有限凸包，允许降维。每个非空暴露面上取值在 $[0,1]$ 的仿射函数都能保界延拓，当且仅当它是上述 Hanner 面的仿射像，要求在该面上可逆。 |

旗数统计所有非空凸极端子集按包含关系组成的极大链。参看[定义核对](DefAudit.md)、[体积递归与证明路线](Verification.md)、[修订稿](WinterRevision.md)。三个重点审查见[跨层截面](AuditMixed.md)、[双块退化](AuditDouble.md)和[正负取向](AuditSigns.md)。最初的五篇稿件保留历史状态，最新证明路线与旧稿有所不同。

## 复核

[96 模块从空目录重编](../Checks/73bf4e0/README.md)覆盖主分类、[关联禁形](Incidence.md)和[二层多面体亏损界](../Lean/WinterFlagGap.lean)。[116 模块增量复核](../Checks/3f9e79e/README.md)按归档字节的 SHA-256 和传递依赖复用 95 个模块，重编 21 个模块，零警告。467 份显式公理报告只含 propext、Classical.choice、Quot.sound。使用 Lean 4.33.1 及 [mathlib 固定版本](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)。[复核脚本](../Lean/Verify.ps1)从新目录构建，以本地已经构建的 mathlib 及其依赖为输入。详见[复核命令](../README.md#formal-verification)。

## 超出原题的结果

* 对不属于等号类的二层 $d$ 维多面体，旗数减上述体积项至少为 $d!/3^d$。该下界没有声称最优。任意非空面上范数至多一的仿射函数可按 $\max(1,\lfloor d/2\rfloor)$ 延拓，见[内蕴维数上界](../Lean/WinterIntrinsicBound.lean)。[偶数维的取等构造](../Lean/WinterCircuit.lean)只需 $d+2$ 个顶点。单形刻面的[逐函数延拓与线性右逆](Simultaneous.md)分别由二值列的半直径和外接半径决定，都需与 1 取最大值。
* [标量无原子图空间](../Lean/NumericalAtomless.lean)在总变差 $A>1$ 时，数值指数和秩一数值指数都等于 $\max(1/A,1-1/A)$。[区间构造](../Lean/NumericalFamily.lean)实现 $[1/2,1)$ 中每个值。
* [五个观测量的积分构造](../Lean/NumericalMeanFive.lean)同时保常数、严格插值任意有限点数据，且数值指数在 $[9/20,28/59]$。后续[精确值定理](../Lean/NumericalExactFive.lean)给出 $700000/1475007$。下界依赖[三个假设](NumericalThreshold.md)，不能直接推广到任意允许有限点插值的函数空间。[无穷维单形面的阈值稿](ThresholdFaces.md)对同一族中的仿射回缩和线性延拓作了区分，其中状态空间与保单位延拓的连接见[回缩定理](../Lean/NumericalRetraction.lean)。

## 查新结论的限度

[查新记录](PriorityAudit.md)区分了结论和方法。Winter 的上界、对称 Mahler 极值分类和 Kalai 旗数下界均已有前作。总仿射函数体积的积分与 [Lian 和 Xue 引理 2.1](https://arxiv.org/pdf/2610.34396#page=2)有实质重合。需要重点比对的是逐刻面限制像的亏损恒等式、保界延拓等价、一般非对称 Hanner 面的必要性以及定量推广。本次可见的 arXiv 最近列表只更新到 12 月 14 日。检索未找到同一完整结论不能证明首创，尤其不能排除尚未索引的 15 日结果。

## 后续增补

[126 模块增量复核](../Checks/d3b9c4a/README.md)重编 14 个模块，复用 112 个，零警告。507 份公理报告均通过检查。

1. [单一仿射关系](CircuitRatio.md)给出恰有 $d+2$ 个顶点的极值与逆定理。非棱锥的极值构型为线段和 $(d-1)$ 维单形在重心处的自由和。其相对亏损趋零而最坏延拓代价趋于三。密度和渐近论证为纸面证明。
2. [图论分支](Coloring.md)从[同步延拓的图表示](Simultaneous.md)出发。在完美图上，最大权 $k$ 可着色诱导子图有 $13/20$ 近似保证，超过 [DeHaan 与 Friggstad 第 5 节](https://arxiv.org/pdf/2406.18835#page=14)提出的起步目标。Lean 验证可行向量到整数解的[取整定理](../Lean/WinterColorRound.lean)。运行时间证明引用经典算法。分裂图松弛间隙的准确上确界和二色的改进界为纸面证明。
3. [数值指数连续族](../Lean/NumericalBoundary.lean)实现闭区间 $[28/59,1]$，使用同一紧空间上的闭线性子空间，均保常数且严格插值任意有限数据。另一个固定扰动族在 $s=0$ 时，[普通收缩线性延拓](../Lean/NumericalThresholdFive.lean)与[保常数收缩线性延拓](../Lean/NumericalRetractFive.lean)存在的条件分别为 $p<1/100002$ 和 $p<1/400008$。等号均排除。这里的 Lean 对象是函数空间及其限制算子。

[136 模块归档增量复核](../Checks/87ce36a/README.md)通过，零警告，545 份显式公理报告。后续 [Winter.Sun.separation](../Lean/WinterSunGap.lean) 已在具体 12 维、26 顶点的二层多面体上实现同一个单形刻面的两种最优延拓代价 $4$ 与 $9/2$。[状态空间](../Lean/NumericalStates.lean)已证明严格插值模型的极点同胚、线性独立和每个有限极点集张成暴露面。

## 极小障碍与状态空间

* [极小障碍定理](JoinLoss.md)已在[实际有限凸包](../Lean/WinterJoinLoss.lean)上证明。在二层多面体的所有含禁配对的上面中选包含极小者 $Q$。其每个非空真面均为 Hanner 面的仿射像。对每个失效的刻面 $F\prec Q$，$F$ 都是两张非空 Hanner 面的联。证明对积刻面重新组合对层的坐标，使同一对失效松弛函数降到更小的面。
* [局部单形条件](SimplexStar.md)只要求一个刻面及其所有共脊邻面是单形。Lean 已证明等大分块、旗数公式和任意非空真面逐函数与同时线性延拓的代价公式。相对体积比的 $11/12$ 锐界为纸面证明。
* [实际状态空间实现](../Lean/NumericalRealization.lean)将每个 $r\in[28/59,1]$ 实现为某紧可度量凸集 $K$ 的连续仿射函数空间的数值指数。极点边界固定到同胚，所有有限维面按同一偏序排列，都是暴露单形且有保界仿射延拓。[固定延拓条件的连续族](../Lean/NumericalEndpoint.lean)在 $[28/59,50000/50001]$ 内实现每个数值指数，保持指定的一族限制算子的所有延拓范数阈值不变。[充分条件](NumericalBudget.md)给出初始区间普通与秩一数值指数的相同显式公式。

## 142 模块全量复编与整数延拓定理

[提交 243682b 的独立复编](../Checks/243682b/README.md)从 Git 归档及空的本地编译目录开始。142 个模块全部通过，零警告，558 份公理报告只列出标准三项。以下是其后增补的定理。

1. [极小障碍的最优线性延拓](FirstLinear.md)适用于任意失效刻面。在包含极小的非等号二层面 $Q$ 上，每张失效刻面 $F$ 的最优逐函数代价与最优同时线性代价相同，都是 $2$ 至 $\lfloor\dim Q/2\rfloor$ 间的整数。存在一个最优算子将 $F$ 上的非负输入延拓为对层上的非正值。[实际有限凸包推论](../Lean/WinterObstructionCost.lean)给出存在性及上下界。
2. [局部单形定理](SimplexStar.md)已补实际坐标模型、回缩、数值指数一及整点均衡分解的 Lean 证明。体积部分仍是纸面证明。
3. [真实仿射空间上的延拓谱](../Lean/NumericalProfile.lean)同时处理暴露面 $A(F)$ 的全部逐函数和线性延拓界。对一族无穷维实空间，[有限维判据](../Lean/NumericalCompression.lean)刻画数值指数和秩一数值指数，且底空间可变。[压缩论文](NumericalCompression.md)中的代数性使用纸面量词消去论证。

## 176 模块归档及新增结果

[增量复核](../Checks/b86dcc4/README.md)重编 34 个模块，复用 142 个未变模块，零警告，667 份公理报告。后续新增下列结果。

* [双层联分解](../Lean/WinterBothJoins.lean)证明，当极小障碍的延拓代价大于二时，失效刻面和对层都分解为 Hanner 面的联。证明见[第 5 节](FirstLinear.md)。
* [数值指数一与无界延拓代价](../Lean/WinterCircuitIndex.lean)同时实现在 $2k$ 维、$2k+2$ 个顶点的二层多面体上。
* [五观测量模型](../Lean/NumericalExactFive.lean)的序列版本指数恰为 $28/59$，积分扰动版本在 $s=1$ 时恰为 $700000/1475007$，后者由满足 $T^3=0$ 的范数一算子达到。[一般均值模型](../Lean/NumericalAttainment.lean)的普通指数由秩不超过均值空间维数的算子达到，秩一指数也由秩一算子达到。[有限维面的回缩](../Lean/NumericalFiniteRetracts.lean)证明此前的共同极点边界实现还具有所有非空有限维面均为连续仿射回缩像的性质。
* [单形刻面的局部亏损](SimplexLoss.md)给出首两个正值 $1/12$ 和 $2/15$，包括等号描述及达到这些数值的多面体。这是纸面证明。

[加强实现定理](../Lean/NumericalSharpProfile.lean)已把共同极点边界及有限维面回缩实现扩充到 $[700000/1475007,1]$。在 $[700000/1475007,50000/50001]$，还可把同一嵌套族无穷维暴露 Bauer 单形面的全部逐个和线性延拓范数条件固定下来。这里不声称整个无穷维面格相同。

## 192 模块归档、极小障碍分类与秩分离

[192 模块复核](../Checks/0613648/README.md)重编 16 个新模块，复用 176 个未变模块，零警告，716 份公理报告。

* [高代价分类](HighCost.md)给出纸面定理。若二层多面体不取等而所有非空真面均取等，并有一个刻面的延拓代价为整数 $k\ge3$，则整个多面体是至少两个 Hanner 面在各自 $k+1$ 顶点特殊单形的重心处的自由和。逆命题也成立，且此时所有刻面的两种代价均为 $k$。[共脊刻面的交叠引理](../Lean/WinterRidgeOverlap.lean)已经形式化，完整分类尚需形式化。
* [指定失效单形刻面的分类](SimplexObstructions.md)同时处理 $k=2$ 和更高代价。精确枚举找出原候选中 $K_{2,3}$ 的反例，现已修正，并纳入部分半整松弛可经整体缩放为二值松弛的非二部图。[测试](../Checks/Simplex/README.md)包含 4 到 7 个顶点的全部无标号图、8 顶点以内的带二部划分图和若干三元集族。
* [保常数的锐界](UnitalStar.md)把非保常数线性截面的最优范数和 Minkowski 不对称度联系起来，给出有容差时的最坏情形。[秩分离](NumericalSeparation.md)中两种五观测量模型的普通指数均由秩二算子取到，秩一指数严格较大。

## 200 模块复核及后续进展

[200 模块复核](../Checks/d304913/README.md)增编八个模块，零警告，739 份公理报告。[高代价分类](HighCost.md)第 4 节已改用避开固定顶点的刻面链，绕开了对底层 Hanner 结构的依赖。[WinterBottomCut](../Lean/WinterBottomCut.lean)证明顶层任一非平凡、满足脊条件的划分会诱导底层的联分解。[特殊单形](../Lean/WinterSpecialSimplex.lean)给出共同松弛中心的构造、唯一性与仿射无关性。[WinterFirstCenter](../Lean/WinterFirstCenter.lean)确定这种中心存在时失效刻面的精确延拓代价。

[数值半径下界](NumericalEnvelope.md)在指定同时观测条件下给出 $25000/53021$ 的普适下界。观测可以有无穷多个，需满足正文中的闭包和算子范数条件。锐常数仍未确定。

## 215 模块复核及单刻面判据

[215 模块复核](../Checks/4d54705/README.md)编译 15 个模块，复用 200 个未变模块，零警告，786 份公理报告。

* [单刻面自由和判据](RidgeCriterion.md)适用于任意二层多面体。图的连通分支恢复分块，给定划分后底层归属和中心唯一。非平凡分解推出所有刻面的两种延拓代价均等于特殊单形顶点数减一。[高代价定理](../Lean/WinterHighCost.lean)和[逐块分类](../Lean/WinterSharpBlocks.lean)已用于实际有限凸包。
* [两观测量算子](../Lean/NumericalTwoRows.lean)给出了指定观测条件下通用锐常数的新上界 $2000000/4233679$。此例的具体算子半径已求出，尚未确定该空间数值指数是否等于上界。[共同指数的实现](../Lean/NumericalSquareStates.lean)在 $[100000/205701,50000/50001]$ 内的每个值都由秩一平方零算子取得，并保留指定面族的延拓与回缩性质。
* [查新记录第 9 节](PriorityAudit.md)覆盖 12 月 15 日新列表四个分类的标题和选定正文。

## 高代价等号障碍的完整分类

[241 模块复核](../Checks/0f4efa4/README.md)增编 26 个模块，零警告，852 份公理报告。此后 [WinterHighClassification](../Lean/WinterHighClassification.lean) 已在本机通过。定理对任意有限生成集的实际凸包成立。必要性将各距离类的重建延拓到一个顶点划分，充分性允许任意有限多个块。$k\ge3$ 时有双向结论，$k=2$ 的构造方向仍然成立。判据采用仿射取值空间定义自由和，等价解释见[手稿第 8 节](HighCost.md)。

[指数对](../Lean/NumericalFamilyPath.lean)在指定嵌套 Bauer 面的延拓与回缩阈值全部固定时可以有非空内部。可实现 $100000/205701\le n\le100000/205641$ 且 $n\le n_1\le4863/10000$ 的每一对。另一个[两观测量模型](../Lean/NumericalTwoStates.lean)给出普通指数 $(2000000/4233679,1]$ 上的实现，左端点开放。

## 本轮交付与边界

* [277 模块联合导入](../Checks/Combined/README.md)成功，14 个关键定理只用标准三公理。分类主线已有[从空目录重编的独立证据](../Checks/243682b/README.md)。联合导入复用了已有的编译产物。
* [五维 CL 空间的吸收角](Steiner.md)给出预印本命题 2 末句的直接反例。Lean 证明数值指数为 1、吸收不等式及完整的距离区间。CL 性质和三点树的解释见纸面证明。Lima 的旧结果与逆向问题高度相关，优先权尚未确定。
* [特殊单形的链接](SpecialLinks.md)给出真实暴露面与共同邻点识别式。[二观测量常数](NumericalPair.md)的两端间距小于 $2.5\cdot10^{-16}$，精确代数刻画仍是纸面候选。[有限秩压缩](NumericalCompression.md)已覆盖全部正整数秩界。
* 单形障碍的全套集合系统分类、若干体积亏损公式和 Steiner 条件的完整分类未计入 Lean 完成项。关于结论与证明方法的新颖性，见[逐项查新记录](PriorityAudit.md)。
