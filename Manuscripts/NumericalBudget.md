# Exact numerical indices from bounds on scalar observations

*15 December 2026. This note concerns real spaces. The general criterion and the explicit five-observation formula are formalized in [NumericalBudget](../Lean/NumericalBudget.lean) and [NumericalPlateau](../Lean/NumericalPlateau.lean).*

## 1. A criterion independent of interpolation

Let $M$ be a compact Hausdorff space with an atomless regular Borel probability $\mu$. Let $I,J$ be finite and nonempty. Suppose $D:Y\to\ell_\infty^J$ is a linear isometry on a nonzero real Banach space, and $q_i\in Y^*$ for $i\in I$. The space $X$ consists of continuous real functions $x_j$ on $M$, one for each $j\in J$, whose vector of means belongs to $D(Y)$. Write $Lx$ for its preimage and set
\[
       \|x\|=\max\left\{\max_j\|x_j\|_\infty,\ \max_i|q_i(Lx)|\right\}.
\]
The map $C:Y\to X$ sends $y$ to the tuple of constant functions with values $(Dy)_j$. Denote the ordinary numerical index by $n$ and the index restricted to rank-one operators by $n_1$. For background on $n_1$ and the general lower bound $1/e$, see [Chica, Martín and Merí](https://www.ugr.es/~mmartins/Curriculum/Papers/pre-ChicaMartinMeri.pdf).

**Theorem.** Put $\beta_i=\max(1,\|q_i\|)$ and $B=\max_i\beta_i$. If
\[
                       \sum_i(\beta_i-1)\le 1,                     \tag{1}
\]
then
\[
                   n(X)=n_1(X)=1/B.
\]
There is a rank-one operator of norm one and numerical radius $1/B$. The result requires neither surjectivity of the observations nor extension from a cube.

**Proof.** Write $R x=(x_j)_j$ for the tuple valued in the ordinary supremum norm. For every operator $T$ the local mean-zero perturbation argument of [NumericalThreshold](NumericalThreshold.md) gives
\[
                        \|R T\|\le v(T).
\]
Consequently $\|T\|\le B v(T)$. If $B=1$ every norm-one operator has radius one. For $B>1$ choose $\|y\|=1$ with $|q_{i_0}(y)|=B$, possible by finite dimensionality. Write $g=C y/B$. We have $\|g\|=1$ and $\|R g\|=1/B$.

Extend $q_i D^{-1}$ from $D(Y)$ to $\ell_\infty^J$ without increasing its norm, writing the extension as a coefficient vector $a_i\in\ell_1^J$. By (1) choose probability weights $w_j$ such that
\[
          w_j\ \ge\ \sum_i\frac{\beta_i-1}{\beta_i}|a_{ij}|.
\]
For each $i$,
\[
     \frac{\beta_i-1}{\beta_i}|q_i(z)|
               \le\sum_j w_j|(Dz)_j|.                             \tag{2}
\]
Let $\sigma$ be a measurable sign of integral zero and define
\[
                       f(x)=\sum_j w_j\int_M\sigma x_j\,d\mu.
\]
Splitting each integral between the two half-measure sets gives
\[
                   |f(x)|+\sum_j w_j|(D Lx)_j|\le1
                   \qquad(\|x\|\le1).                              \tag{3}
\]
Moreover $\|f\|=1$. Approximate $\sigma$ in $L^1$ by continuous functions with modulus at most one. Their means tend to zero. Subtract the means and divide by one plus the modulus of the means. Using each corrected function on every copy produces unit-ball inputs with $Lx=0$ and $f(x)\to1$.

Set $T x=f(x) g$. This rank-one operator has norm one. Its ordinary supremum output has norm at most $1/B$ on the unit ball. Whenever $|q_i(Lx)|=1$, (2) and (3) give $|f(x)|\le1/\beta_i$ and hence
\[
                |q_i(L T x)|\le\beta_i^{-1}|q_i(y)|/B\le1/B .
\]
The finite active-coordinate argument of [NumericalActive](../Lean/NumericalActive.lean) yields $v(T)\le1/B$. Indeed for each fixed unit $x$, both $\|x\pm tTx\|$ are at most $1+t/B$ for all sufficiently small positive $t$. This follows from the preceding tests and the strict slack of each remaining coordinate. Applying any norming functional of $x$ proves the bound. $\square$

**Two refinements.** The proof works with arbitrary upper bounds $\beta_i\ge\max(1,\|q_i\|)$ if some row achieves their largest value. This is the statement formalized as **MeanGraph.budget_exact**. More generally, for a chosen maximizing direction $y$, (2) is needed only with the left coefficient replaced by $\max(0,1-|q_i(y)|^{-1})$, interpreted as zero if $q_i(y)=0$. For instance, $\sum_i\|q_i\|\max(0,1-|q_i(y)|^{-1})\le1$ suffices. The latter refinement is a paper consequence.

## 2. An explicit index formula on a path with a fixed extension profile

Use the five observations of [ThresholdFaces](ThresholdFaces.md), with $\delta=1/100000$. Let
\[
 B_0=59/28,\quad B_1=58/33,\quad B_2=15/11,\qquad
 s_*=\frac{4-7\delta}{B_0+2 B_1}.
\]
The norm bounds of the five rows, in order $0,(1,+),(1,-),(2,+),(2,-)$, are
\[
      b_i(s)=\max(1+\delta,s B_i)+\delta ,
\]
using $B_1$ or $B_2$ on both signs of the corresponding pair. Indeed the norm on each of the two mean vectors is the sum of the $\ell_1$ norm of its scalar part and the $\ell_\infty$ norm of its remaining coordinates. The two mean vectors are combined by a maximum. The largest bound $b_0$ is achieved by setting the upper block of the pair to pure cube data $-1$ and the lower block either to pure cube data $1$ or to the second scalar unit vector, according to the larger term.

All five bounds increase weakly on $s\ge0$. At $s_*$ the first three use the scalar term, and the last pair uses $1+\delta$. The sum of the excesses is $(B_0+2B_1)s_*+7\delta-3=1$. Therefore
\[
 \boxed{\quad
 n(X_s)=n_1(X_s)=\big(\max\{1+\delta,59s/28\}+\delta\big)^{-1},
       \qquad 0\le s\le s_* .
 \quad}
\]
This interval runs to approximately $0.711441$. Its initial plateau ends at $28(1+\delta)/59$. For each
\[
          (59s_*/28+\delta)^{-1}\le r\le (1+2\delta)^{-1}
\]
a direct choice is $s=(28/59)(1/r-\delta)$. The endpoint indices are approximately $0.667059$ and $0.999980$. Every one of these spaces has the same profile of admissible linear extension costs on all initial intervals. In particular the extension profile does not determine even the rank-one numerical index.

The Lean theorems **Five.initial_exact**, **Five.plateau** and **Five.parameter_of_index** use forty interval copies. The argument applies unchanged to the larger sign families in [ThresholdFaces](ThresholdFaces.md). The sufficient condition (1) ends at $s_*$ for this model. No claim of optimality for that stopping point is implied.
