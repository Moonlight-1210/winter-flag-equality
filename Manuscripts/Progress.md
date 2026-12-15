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
* [五个观测量的积分构造](../Lean/NumericalMeanFive.lean)同时保常数、严格插值任意有限点数据，且数值指数在 $[9/20,28/59]$。尚未确定精确值。下界依赖[三个假设](NumericalThreshold.md)，不能直接推广到任意允许有限点插值的函数空间。[无穷维单形面的阈值稿](ThresholdFaces.md)对同一族中的仿射回缩和线性延拓作了区分，其中状态空间与正保单位回缩的连接仍是纸面证明。

## 查新结论的限度

[查新记录](PriorityAudit.md)区分了结论和方法。Winter 的上界、对称 Mahler 极值分类和 Kalai 旗数下界均已有前作。总仿射函数体积的积分与 [Lian 和 Xue 引理 2.1](https://arxiv.org/pdf/2610.34396#page=2)有实质重合。需要重点比对的是逐刻面限制像的亏损恒等式、保界延拓等价、一般非对称 Hanner 面的必要性以及定量推广。本次可见的 arXiv 最近列表只更新到 12 月 14 日。检索未找到同一完整结论不能证明首创，尤其不能排除尚未索引的 15 日结果。
