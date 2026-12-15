# Winter 猜想 3(ii) 的独立查新记录

2026 年 12 月 15 日，上海。重点查阅 12 月 12 日至 15 日可见的更新，并追溯更早的直接先例。下文的仓库时间取自 GitHub 提交元数据，按 UTC 列出。一次提交只能说明相应快照的状态，不能用作其中每条定理的首发日期。

**最重要的发现是有一处完整的方法重合。** Lian 和 Xue 已经用相同的积分计算得到整块仿射函数体的体积。查到的材料中尚未发现对任意多面体的 Winter 等号分类，亦未见将每个棱面的限制像体积与递归亏损相等同的完整论证。后两点仍须作优先权与正确性的独立审查。

## 1. 先分清四个问题

设 \(\Phi(P)\) 为满旗数，\(d=\dim P\)，\(B_P=(P-P)^\circ\)，\(W(P)=(d!)^2|P|\,|B_P|\)。[Winter 的版本页](https://arxiv.org/abs/2610.09990)本次显示 v1，提交于 2026 年 10 月 7 日 12:51 UTC。[原文第 2 页](https://arxiv.org/pdf/2610.09990#page=2)已提出分类，原作者拥有猜想本身的优先权。

| 目标 | 直接可核对的前作 | 与等号分类的关系 |
|---|---|---|
| \(W(P)\le\Phi(P)\) | [Winter，定理 1 及第 2、3 节](https://arxiv.org/pdf/2610.09990) | 上界已证。3(ii) 要求一般等号体恰为 Hanner 多面体及其非空面。 |
| 中心对称 \(P\) 的 \(\Phi(P)\ge2^d d!\) | [KitaKen1，Lean 结论第 90–113 行](https://github.com/KitaKen1/funk-volume-kalai-flags/blob/4e019e44b33cd88169563bbda75e3aa1fc800f68/lean/FinalTheorems.lean#L90-L113)，[11 月 13 日快照](https://github.com/KitaKen1/funk-volume-kalai-flags/commit/4e019e44b33cd88169563bbda75e3aa1fc800f68) | 文件中的 kalaiFullFlags 给数值下界，symmetricFunkVolume 给 Funk 体积估计。另见[局部反阻塞多面体的结果](https://arxiv.org/abs/2507.22284)及[此前的 Funk 几何工作](https://msp.org/gt/2025/29-7/gt-v29-n7-p06-p.pdf#page=38)。 |
| Mahler 体积积最小值及其等号体 | [OpenAI 数学合集第 087 项](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/overview.tex#L256) | 对称体的 Hanner 最小化结论可以帮助推导 Kalai 问题。一般体的 Mahler 最小化与 \(W(P)\) 的等号条件不同。 |
| Hanner 截面或投影的非空面个数下界 | [Wu 和 Peng，Hexagon 11 月 30 日条目](https://hexagonmath.org/2611.01416v1)，[条目所列归档](https://doi.org/10.5281/zenodo.24647765) | \(3^{d-1}\) 计数对象为面，满旗则是一整条面链。所列代码仓库本次无法直接复查。 |

**逻辑检验。** 对原点对称的 \(P\)，有 \(B_P=\tfrac12 P^\circ\)。若已知对称 Mahler 下界，则
\[
  2^d d!\ \le\ W(P)\ \le\ \Phi(P).
\]
因此若满旗数取最小值，两步均取等号。单独知道第二步取等号并不能靠这条链推出第一步取等号。把两个下界合用，依然需要额外的刚性论证才能从 Winter 等号推出 Hanner 分类。在一般情形中，3(ii) 还要求覆盖缺乏中心对称的面。

## 2. 近期合集、作者和形式化项目

| 核对对象与快照，UTC | 读到的具体内容 |
|---|---|
| [Winter 主页](https://martinwintermath.github.io/)及[12 月 11 日 20:10 更新](https://github.com/martinwintermath/martinwintermath.github.io/commit/289a9ecb49dfe570b38ff806270a07538066f1fb)，上海时间已是 12 日 | 主页介绍原不等式及其条件性推论。此次更新有关访问活动。 |
| [Winter 的 Lean 项目页](https://martinwintermath.github.io/lean-polyhedra.html)所指向的 [Polyhedral，12 月 14 日 10:16](https://github.com/ooovi/Polyhedral/commit/6cf016e6f08ea9ae8135b4adab6c294ccaf64fd2) | 锥、对偶、面与齐次化。该提交以齐次化处理锥的 Krein–Milman 定理。这些是潜在可复用的基础。 |
| [OpenAI math，12 月 12 日 17:28](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1) | 按 Hanner、Winter、Kalai、Makai 和 flag number 核对[合集目录](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/overview.tex)。直接相关的是 087。另有 Kahn–Kalai 和 Toms–Winter 等异题命中。 |
| Google DeepMind 的 [Formal Papers，12 月 11 日 15:53](https://github.com/google-deepmind/formal-papers/commit/6fbdced1be1cb1154052f19f5ca64052e32dc819)和 [Formal Conjectures，12 月 15 日 02:08](https://github.com/google-deepmind/formal-conjectures/commit/91804c04e56b45f7b1a8c398737b9df77a3118d8) | [MakaiVolume.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/Convex/Polytope/MakaiVolume.lean#L322)含 Makai 体积、仿射不变性、单纯形与立方体计算及低维下界。[2026 年论文分库中的 Hanner 命中](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2601.21594/README.md)为 \(L^p\) 空间的 Hanner 不等式。 |
| [Meta Atlas Lean，12 月 15 日 03:26](https://github.com/facebookresearch/atlas-lean/commit/f1d9016b2422c310a858d35c27a9efb2085f1c94) | [HannerPolytope.lean](https://github.com/facebookresearch/atlas-lean/blob/f1d9016b2422c310a858d35c27a9efb2085f1c94/MathlibExt/Analysis/Convex/HannerPolytope.lean#L55)已有递归定义，可对照线性同构与两种和运算的约定。关联目录针对对称 Mahler。 |
| [Toolbloxindex 公开合集，12 月 15 日 04:50](https://github.com/Toolbloxindex/solved-problems/commit/d6bea761c938ed8e11bbdd568392e6d3405d5e9d) | [直接引用 Winter 的证明稿](https://github.com/Toolbloxindex/solved-problems/blob/d6bea761c938ed8e11bbdd568392e6d3405d5e9d/research/faifman-funk-hanner-volume/PROOF.md#L3-L21)处理配对矩和小半径 Funk 比较，涉及至多八个顶点或棱面的三维对称体及相关组合。[该稿元数据](https://github.com/Toolbloxindex/solved-problems/blob/d6bea761c938ed8e11bbdd568392e6d3405d5e9d/research/faifman-funk-hanner-volume/metadata.json#L48-L50)列 12 月 8 日。 |

另查阅 [Axiom](https://axiommath.ai/research/publications/)、[Google DeepMind](https://deepmind.google/research/publications/)、[Anthropic](https://www.anthropic.com/research) 和 [Hexagon](https://hexagonmath.org/) 的公开发布页。它们是选列或动态索引，允许作有限的排查。还有一项[按原文编号提取的研究问题](https://github.com/incrediblecrab/armchair-mathematics/blob/d7afed527db9eada78f99087ede3593d1c858804/results/arxiv-sweeps/extract/2610.09990v1.md)，可见文字给出测试方向，未提供完整证明。

## 3. 哪些方法已有直接先例

**整块函数体体积。** [Lian 与 Xue，10 月 25 日预印本，引理 2.1](https://arxiv.org/pdf/2610.34396#page=2)令 \(S(P)=\operatorname{conv}(\pm(1,P))\)。对 \(f(x)=c+u(x)\)，条件 \(0\le f\le1\) 等价于 \((2c-1,2u)\in S(P)^\circ\)。这个仿射变换的雅可比绝对值为 \(2^{d+1}\)。他们得到的第一个公式给出
\[
  2^{d+1}|E(P)|=|S(P)^\circ|
  =\frac{2^{d+1}}{d+1}|B_P|.
\]
他们也沿常数坐标积分，再用齐次性。这覆盖了本项目该步的结论和证明。其论文以此处理 Makai 下界。它并未在该引理中给出各棱面限制像的体积。

**对称分支。** [Lima 1978 年文献](https://www.numdam.org/article/AIF_1978__28_3_35_0.pdf#page=2)已回顾 Hanner 的面判据。[OpenAI 的中位点论证](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026/build/sections/median.tex#L155)与[分类源码](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Analysis/Mahler/Classification.lean)亦涉及中位点、三球性质与 Hanner 分类。旧稿中的经典等价条件应引用。新稿第 5 节以极体中的两个平行四边形和禁面完成归纳，这条具体推导应另行评价。

**值得逐式比对的部分。** [修订稿](WinterRevision.md)第 2 节和 Winter 都按线性目标的最优顶点分区。Winter 继续作逐旗的三角剖分与行列式估计。修订稿将同一棱面所有可延拓仿射函数放在一起，通过端点唯一性计算限制像的体积，给出
\[
 \sum_{F\text{ 棱面}} W(F)-W(P)
 = d((d-1)!)^2\sum_F |F|\,|E(F)\setminus \rho_F E(P)|.
\]
应将此等式、逐面保值域延拓与尖锐性的等价、二值延拓以及向非对称 Hanner 面的归纳合起来评估。普通投影公式、Fubini、顶点分区与二层多面体术语本身均已有先例。[双块统一排除论证](AuditDouble.md)是可单独核对的有限几何环节。

**Banach 空间分支。** [Chica、Martín 和 Merí 的工作](https://www.ugr.es/~mmartins/Curriculum/Papers/pre-ChicaMartinMeri.pdf)已讨论秩一数值指数。该术语本身不能成为创新点。[数值指数稿](NumericalIndex.md)的具体孤立点与无原子测度耦合公式、[稳定集稿](StableGap.md)的定量界都应接受各自领域的进一步查新。本次以 Winter 为中心的检索不足以判定这两项的优先权。

## 4. 可复查范围与缺口

直接查阅的 arXiv 最新列表包括 [math.MG](https://arxiv.org/list/math.MG/recent)、[math.CO](https://arxiv.org/list/math.CO/recent)、[math.CO 续页](https://arxiv.org/list/math.CO/recent?skip=50&show=50) 和 [math.FA](https://arxiv.org/list/math.FA/recent)。**可见的最新公告日为 12 月 14 日星期一。** 即使一些代码库和 Hexagon 已有 15 日的项目，仍不能断言 15 日的 arXiv 公告已覆盖。另查原编号、题名及 Hanner polytopes and their faces、Winter Conjecture 3(ii)、Makai flag number、facet restriction、affine extension、Cauchy projection、numerical index hyperplanes 等组合。GitHub 代码检索主要覆盖已索引的默认分支。以上记录只读原文、源码及元数据，没有重跑外部项目，没有上传本地内容。

**结论限度。** 目前可支持的说法是，在这些可见资料中尚未找到先行的完整 3(ii) 证明。索引延迟、其他术语、未公开工作和未检索的仓库都可能改变结论。文献排查不构成本项目证明正确性的依据。

## 5. 分类证明完成后的复查

再次查询原编号、题名、12 月 11 日以后的 Makai、Hanner、Winter、flag equality 组合以及 earlier work on vertex-facet incidence and slack matrices。三类 arXiv recent 页面此次仍只列至 12 月 14 日。需补充的前例是 [Higashitani、Padrol 和 Sanyal，定理 1.1、3.2](https://arxiv.org/pdf/2605.22594#page=4)，其中 0/1 多面体的闵可夫斯基加项可由直积分解和变形立方体描述。混合截面的某些几何刚性结论可以用该理论和法扇来解释。这限制了可以单独声称的新颖性，具体证明见 [MixedRigidity](MixedRigidity.md)。[Aprile 等](https://arxiv.org/abs/2106.12829)的二层松弛矩阵分解也与新的[关联判据](Incidence.md)有关。现有检索没有排除尚未索引的证明，特别是新发布的仓库。当前的 Lean 结果与原创性判断分开记录。


## 6. 12 月 15 日 16 时 30 分左右复查

* OpenAI 数学仓库北京时间 15 时 46 分的[目录更新](https://github.com/openai/math/commit/d8a83e95f2784780115951f4e26343f0de305676)已纳入。本次比较了[前版 CONTENTS.md](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/CONTENTS.md)与[新版 CONTENTS.md](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/CONTENTS.md)，也对比了两版 overview.tex。由 379 个结果族、748 篇稿件增至 380 个结果族、752 篇稿件。四个新增题目都在第 385 项，涉及 Beal 猜想及相关数论问题。[第 087 项](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/overview.tex#L258)的目录文字未变。GitHub 普通文件差分最多只返回本次变更的前 300 项，未逐行核查全部 Lean 差分。
* Winter 主页和 Polyhedral 的可见最新提交与前查一致。另比对 [Atlas Lean 新提交](https://github.com/facebookresearch/atlas-lean/commit/67f7475daa44a77645e8b705c28d924714b42353)和 [Toolbloxindex 新提交](https://github.com/Toolbloxindex/solved-problems/commit/dabfbef48b22639a4a765149ff775277c062d052)相对于前述快照的文件名变化，未发现直接相关的新增文件。GitHub 提交信息检索不能覆盖未索引的代码。arXiv 三个 recent 列表在北京时间 16 时 11 分可见的最新公告仍为 14 日。
* [单个仿射关系的研究](CircuitRatio.md)用到 [Proschan 的集中度原理](https://doi.org/10.1214/aoms/1177699798)和 [Ball 的立方体截面上界](https://doi.org/10.1090/S0002-9939-1986-0840631-0)。二层单纯多面体的组合分类已有 [Grande 博士论文推论 2.3.8](https://d-nb.info/1080171061/34#page=51)。这些结果本身不计为新成果。
* [同步延拓](Simultaneous.md)中 3-sun 的图论障碍见 [Ding、Zang 和 Zhao 第 2 页](https://arxiv.org/pdf/1608.04572#page=2)。[着色研究](Coloring.md)直接对照 [DeHaan 与 Friggstad 第 5 节](https://arxiv.org/pdf/2406.18835#page=14)的问题。检索了 2025–2026 的 MkCS、perfect graphs、minimum sum coloring、LP rounding、maximum k-colorable induced subgraph 和更早的 k-MCS 双准则算法。需要继续核查 13/20 保证和分裂图的最优松弛间隙。前作中的已有运算、图表示和选择算法均作单独引用。


## 7. 北京时间 12 月 15 日 17 时前后的检查

[原题页面](https://arxiv.org/abs/2610.09990)和 [math.MG](https://arxiv.org/list/math.MG/recent)、[math.CO](https://arxiv.org/list/math.CO/recent)、[math.FA](https://arxiv.org/list/math.FA/recent)的最新可见列表再次检查，列表的首日仍为 12 月 14 日。查了原编号、Makai volume、HannerFace、flag number 与 Mahler 的组合，以及从 12 月 11 日起的 GitHub 提交信息。逐一回查 [Winter 主页源文件](https://github.com/martinwintermath/martinwintermath.github.io/commit/289a9ecb49dfe570b38ff806270a07538066f1fb)、[Polyhedral](https://github.com/ooovi/Polyhedral/commit/6cf016e6f08ea9ae8135b4adab6c294ccaf64fd2)、[OpenAI](https://github.com/openai/math/commit/d8a83e95f2784780115951f4e26343f0de305676)、[Formal Papers](https://github.com/google-deepmind/formal-papers/commit/6fbdced1be1cb1154052f19f5ca64052e32dc819)、[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/commit/91804c04e56b45f7b1a8c398737b9df77a3118d8)、[KitaKen1](https://github.com/KitaKen1/funk-volume-kalai-flags/commit/4e019e44b33cd88169563bbda75e3aa1fc800f68)、[Atlas Lean](https://github.com/facebookresearch/atlas-lean/commit/67f7475daa44a77645e8b705c28d924714b42353)及 [Toolbloxindex](https://github.com/Toolbloxindex/solved-problems/commit/dabfbef48b22639a4a765149ff775277c062d052)的提交指针，未见相对于以上记录的新版本。评价新颖性时剔除了本项目自己的命中。

Banach 空间分支须区分三个已有结论和新问题。

* [Boyko、Kadets、Martín、Werner，命题 2.5](https://arxiv.org/pdf/math/0509374#page=5)已经刻画有限余维函数子空间的 C-rich 条件，关键是约束测度的支撑是否避开孤立点。这里共同极端边界上的五个孤立点进入约束。不能把无孤立点时的结论直接移植过来，也不能把隔离点的作用本身当作新发现。
* [Chica、Martín、Merí，第 2–3 页](https://www.ugr.es/~mmartins/Curriculum/Papers/pre-ChicaMartinMeri.pdf#page=3)已经讨论秩一数值指数、等价范数下的连续性以及普通数值指数、紧算子数值指数和秩一指数之间的严格不等式。需要查新的是在严格有限插值、全部有限维面均可仿射回缩等附加结构之下的具体结果，以及给定均值模型的有限维化和取到。一般的严格分离不作为创新点。
* [极小失效刻面](FirstLinear.md)中 Hahn–Banach 保范延拓和正负分解是经典步骤。独立问题在于如何从双点证书得到对整个对层的控制、逐个延拓与线性右逆的相同整数代价和双层的联分解。[单形刻面亏损](SimplexLoss.md)使用经典均匀和的分布公式。两个离散亏损值及其几何实现仍待专门查新。

这些检索只覆盖当时工具可以返回的资料，不能排除异名成果、未公开稿件、索引延迟或并行发现。

## 8. 专门检查特殊单形与指定刻面

* [Fiorini、Fisikopoulos、Macchia，Two-Level Polytopes with a Prescribed Facet](https://vissarion.github.io/publications/2L-prescribed-facet-ISCO.pdf#page=3)对给定刻面的二层延拓发展了系统方法，并研究由与线段作积和取双棱锥逐次构建的 Hanner 刻面。指定刻面与二值坐标框架本身属于已有理论。本次关心的是所有非空真面均取等且延拓代价大于二时的整体分解。
* 特殊单形是 Athanasiadis 提出的经典概念，定义及应用见 [de Wolff](https://arxiv.org/pdf/1009.6158#page=1) 和 [Ohsugi 命题 3.1](https://arxiv.org/pdf/1302.2899#page=9)。压缩格多面体的 Gorenstein 判据已有文献。本项目[高代价分类稿](HighCost.md)将共同松弛值与特殊单形联系起来，以配对两个层面的分解。这一具体分类仍须查新。
* [单形刻面分类](SimplexObstructions.md)的图松弛半整数性、均匀集族的团结构及图枚举均不作为新工具主张。[枚举脚本](../Checks/Simplex/README.md)用于内部交叉验证，没有代替数学证明。

## 9. 12 月 15 日新批次

北京时间 17 时 23 分通过直接下载补齐网页缓存中尚未刷新的列表。取每页首日为 2026 年 12 月 15 日的 [math.MG](https://arxiv.org/list/math.MG/recent?show=2000)、[math.CO](https://arxiv.org/list/math.CO/recent?show=2000)、[math.FA](https://arxiv.org/list/math.FA/recent?show=2000) 和 [math.OC](https://arxiv.org/list/math.OC/recent?show=2000) 列表，分别取得 31、181、62、96 条，按 arXiv 编号去重共 352 条。这里只对标题进行全量筛选，对相关性较高的稿件另查摘要和正文。滚动列表会改变，复核当日编号集合时使用每类升序编号、每行一个、末尾保留换行的 UTF-8 文本，SHA-256 依次为

* MG — efaf14a00a850f3eab00c127358297920c39398b07ef8f9020fa891bc1364a7e
* CO — 1e348f8cd870b12f572f7d3ee4c5613abf48437654815db3f0a7426bd6b1b2fe
* FA — c91f9dd7a303759fd63a0d9fb04cb424204bf3beab169a15600b00677a2a461f
* OC — a96231dd053d832461a3e0b7399f9c41fb713c749bc5c02591b0574c33d4eb0b

| 新稿 | 结论对照 | 方法对照或核查边界 |
|---|---|---|
| [Finite affine systems for flag vectors of polytopes](https://arxiv.org/pdf/2612.21555#page=2) | 固定高维时旗数仿射整数方程的可判定性 | 明确用到 Kalai 的旗形式卷积。本文以仿射函数的取值体和逐面延拓研究等号 |
| [Hardness of deciding flag f-vectors of balanced polytopes](https://arxiv.org/pdf/2612.21494#page=2) | 平衡单纯多面体的旗向量和相关偏序结构的识别复杂度 | 将 DIVISOR 编码进旗向量 |
| [Extremal facet counts for symmetric edge polytopes](https://arxiv.org/pdf/2612.21463#page=2) | 图对应多面体的刻面数极值与等号 | 极大割覆盖、连通划分等图论方法 |
| [Simple uniform polytopes in every dimension](https://arxiv.org/pdf/2612.21008) | 简单均匀多面体按正交直积分解 | 有分解概念交集，假设与所分类的对象不同 |

上表四篇还在正文中查找了 Mahler、Hanner、Winter 和 Makai，未见相应匹配。另查 [指定重心密度](https://arxiv.org/abs/2612.20133)、[整多面体的内部格点](https://arxiv.org/abs/2612.21284)、[Lipschitz 自由空间](https://arxiv.org/abs/2612.20322)、[紧扰动与分解反例](https://arxiv.org/abs/2612.19979)、[自反空间构造](https://arxiv.org/abs/2612.20780) 和 [弦图动态规划](https://arxiv.org/abs/2612.22162)等摘要。17 时 20 分再查第 7 节八个仓库，所见提交指针不变。检索范围内暂未发现同一 Winter 等号分类或同一延拓分类方法。此记录无法排除其余学科、未索引结果或异名论文。

对高代价分类中分解部分的专门检索包括二层极体的直积识别、自由和、松弛矩阵的积等。应对照 [Aprile 等人的松弛矩阵分解](https://arxiv.org/abs/2106.12829)。本项目所需的更具体问题是，能否只检测一个刻面外的顶点是否落在共同的脊邻面内，就恢复全部自由和因子。

## Absorbing angles and three-ball intersections

[Martini, Swanepoel and de Wet, Proposition 2](https://arxiv.org/pdf/1108.5046#page=4) includes an implication from CL to Steiner antipodality. The [six-coordinate example](Steiner.md) tests it directly with unit vectors. This observation concerns the linked version. No claim about every published version or the absence of a correction is intended. [Lima, Theorems 5.1 and 5.4](https://doi.org/10.1007/BF02384471) treats the classical separation and CL obstructions. In particular an identity of the form $\sum_{i=1}^p y_i+x_1=x_2+\sum_{i=1}^p z_i$ for unit vertices with $p\ge2$ gives distance at most $2/p$ between the two means. When their minimal faces are disjoint, this suffices to violate the strict gap. We do not claim that CL argument as new. The general vertex intersection formula and the explicit absorbing family require separate priority checks.

## 主稿定稿前的增量复查，2026 年 12 月 15 日晚

本轮针对 [Winter 原文第 2 页](https://arxiv.org/pdf/2610.09990#page=2) 提到的两个等号问题，组合检索了原编号、作者名、旗数、Makai 体积、Hanner 面、二层多面体与仿射函数延拓。复查所见结果没有给出可核实的、针对一般多面体的同一完整分类。这是检索结果的边界。不同术语、未被索引的材料和最新的未公开证明仍可能改变判断。白天的 352 条分类排查见第 9 节，晚间没有把同一批标题重新计为新检索。

* [Faifman、Vernicos 与 Walsh 的猜想 10.1](https://doi.org/10.2140/gt.2025.29.3773)提出中心对称上界。Winter 给出上界与一般版本。主稿定理 1.1 和推论 1.2 的目标是刻画等号。
* [Lian 与 Xue 的引理 2.1](https://arxiv.org/pdf/2610.34396#page=2)覆盖整个函数体的体积和积分法。主稿引理 2.1 已明确致谢。命题 2.2 逐刻面计算限制像，并借助端点唯一性、雅可比与棱锥体积求和。Winter 也按最优顶点分区。优先权比较应落到这几步的组合。
* [Asimow 的延拓工作](https://msp.org/pjm/1970/35-1/pjm-v35-n1-p03-s.pdf)与 [Hanner 的交性质](https://doi.org/10.7146/math.scand.a-10456)属于既有背景。主稿第 5 节给出极体中两个平行四边形的直接归纳。对任意面逐级保持值域的条件、该构造及第 8、9 节的局部障碍仍需分别查新。
* 18 时 43 分左右复核仓库最新提交。相对下午一轮，[Polyhedral](https://github.com/ooovi/Polyhedral/commit/91cd36092cb28abe719c30bfe74435950711e47c) 的最新提交说明为更新 mathlib，[Atlas Lean](https://github.com/facebookresearch/atlas-lean/commit/40cb3bbabcde055d74401926ce28e9521ea2a79a) 为文档重建。Winter 主页、OpenAI math、DeepMind 两库、Toolbloxindex 及 KitaKen1 的头提交未变化。这里只比较提交标识与摘要，没有据此推断整库不存在相关工作。PEIWEIWU-AYS 名下的 Hanner 截面仓库仍返回 404。
