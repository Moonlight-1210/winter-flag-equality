# Five scalar observations and a rank-two operator

*Research note, 15 December 2026. All spaces are real. [NumericalFive.lean](../Lean/NumericalFive.lean) checks the sequence-space result, the exact radius and the robust inequalities below. For the related system of interval means the compact convex realization is proved in [NumericalRealization.lean](../Lean/NumericalRealization.lean).*

## 1. Statement

Let $v(T)$ be the numerical radius of a bounded operator, the supremum of $|f(Tx)|$ over $\|x\|=\|f\|=f(x)=1$. The numerical index $n(X)$ is the infimum of $v(T)$ over operators of norm one on $X$.

Consider a Banach space $X$ with a map $R:X\to Z$ and finitely many scalar observations $Q_i$ satisfying
\[
 \|x\|=\max\{\|Rx\|,\max_i|Q_i x|\},\qquad
 Q(B_X)=[-1,1]^I,\qquad
 \|RS\|\le v(S)\quad(S\in\mathcal L(X)).
\]
We construct such a space with five observations and a rank-two operator $T$ with
\[
      \|T\|=1,\qquad T^3=0,\qquad v(T)=\frac{28}{59}.
\]
Consequently
\[
                    \frac9{20}\le n(X)\le\frac{28}{59}
                          =0.47457627\ldots .
\]
The lower bound is the general [simultaneous-constraint estimate](../Lean/NumericalImproved.lean). The upper bound improves the analogous three-observation example with $10/21$. The subsequent calculation in [NumericalSeparation](NumericalSeparation.md) gives the exact equality $n(X)=28/59$ and the strict rank-one separation. It also improves the mean example to $n(X_{\rm av})=700000/1475007$.

## 2. The finite-dimensional calculation

Take $Y=\mathbb R\oplus_1\mathbb R\oplus_1\ell_\infty^5$, with coordinates $(a,b,w)$ and norm $|a|+|b|+\|w\|_\infty$. Write $I=\{0,(1,+),(1,-),(2,+),(2,-)\}$ in this order. Define
\[
 A=\frac{59}{28},\quad r=A^{-1},\qquad
 (B_1,C_1)=\left(\frac{58}{33},\frac{29}{40}\right),\quad
 (B_2,C_2)=\left(\frac{15}{11},\frac{14}{15}\right).
\]
For $\sigma=\pm1$ set
\[
 q_0=Ab+w_0,\qquad q_{j,\sigma}=\sigma C_j a+B_j b+w_{j,\sigma}.
\]
The image of $B_Y$ contains the five-cube, using $a=b=0$. Put $h=(0,-1,1,-1,1)$ and
\[
 U(a,b,w)=(0,ra,rbh).
\]
Then $\|U\|=r$, $U^3=0$, and
\[
 q_0(Uy)=a,\qquad q_{j,\sigma}(Uy)=r(B_j a-\sigma b).
\]
Their absolute values are at most one for $\|y\|\le1$. The vector $e_a=(1,0,0)$ satisfies $\max_i |q_i(e_a)|\le1$ and $q_0(Ue_a)=1$.

**Robust estimate.** Put $\epsilon=1/50000$. If $\|y\|\le1$, $\max_k |q_k(y)|\le1+\epsilon$ and $|q_i(y)|\ge1-\epsilon$, then $|q_i(Uy)|\le r$.

Negate $y$ if necessary to make the selected observation positive. From $|w_k|\le1-|a|-|b|$ we obtain
\[
 |a|+(1+A)|b|\le2+\epsilon,\qquad
 (1+C_j)|a|+(1+B_j)|b|\le2+\epsilon .
\]
We also have $2|a|+2|b|\le2$. Each desired one-sided inequality is of the form $B x-d b\le1$, for $x=a$ or $x=-a$. In the table below the selected row supplies $gx-h' b\le\epsilon$, and the previous bounds supply $M x+N b\le2+\epsilon$.

| Selected row | $x$ | $(g,h')$ | $(B,d)$ | $(M,N)$ |
|---|---|---|---|---|
| $0$ | $\pm a$ | $(1,A-1)$ | $(A,0)$ | $(1+C_1,1+B_1)$ |
| $(1,\sigma)$ | $\sigma a$ | $(1-C_1,B_1-1)$ | $(B_1,1)$ | $(1+C_2,1+B_2)$ |
| $(1,\sigma)$ | $-\sigma a$ | $(1+C_1,B_1-1)$ | $(B_1,-1)$ | $(1,1+A)$ |
| $(2,\sigma)$ | $\sigma a$ | $(1-C_2,B_2-1)$ | $(B_2,1)$ | $(2,2)$ |
| $(2,\sigma)$ | $-\sigma a$ | $(1+C_2,B_2-1)$ | $(B_2,-1)$ | $(1,1+A)$ |

For example the second row follows from $1-\epsilon\le C_1 x+B_1 b+1-|a|-|b|$ with $|a|\ge x$, $|b|\ge b$. This calculation also explains the two extra observations. Their projected bounds control the output at the first pair of active coordinates.

Multiply the two inequalities by
\[
 \alpha=\frac{BN+dM}{gN+h'M},\qquad
 \beta=\frac{h'B-gd}{gN+h'M}
\]
respectively. Both coefficients are nonnegative in every row. Summation gives $Bx-db\le2\beta+\epsilon(\alpha+\beta)$. In order down the table, the largest permitted errors $(1-2\beta)/(\alpha+\beta)$ are
\[
 \frac{409}{2106890},\quad\frac{72}{311197},\quad
 \frac{5371}{9168988},\quad\frac4{9359},\quad\frac{509}{1907}.
\]
Each exceeds $\epsilon$, proving the claim. The same calculation with a single pair, $(A,B_1,C_1)=(21/10,7/4,5/7)$, and $(M,N)=(2,2)$ for the positive test of that pair gives the three-observation shift.

## 3. Sequence space and exact radius

Let $X$ consist of convergent $Y$-valued sequences, write $Lx$ for the limit and $C y$ for the constant sequence, and put
\[
 \|x\|_X=\max\{\sup_m\|x_m\|_Y,\max_i|q_i(Lx)|\},\qquad T=CUL.
\]
The norm is equivalent to the sup norm. Take $R$ to be the identity into the original sequence space, and $Q_i=q_iL$. Constant sequences with $a=b=0$ give the full cube. The estimates of Section 2 and the input $Ce_a$ prove $\|T\|=1$ and $\|RT\|=r$. The rank and nilpotence follow from $LC=1_Y$.

Here is why $\|RS\|\le v(S)$ for every operator $S$ on $X$. The functionals $f(a,b,w)=\pm a\pm b+w_j$ norm $Y$. For each fixed $f$ the unit ball of $Y$ is the convex hull of its points satisfying $|f|=1$. Indeed these include the four signed scalar vectors and all cube vertices. For a fixed sequence position $m$, change only $x_m$ in a unit ball vector to obtain a convex decomposition into vectors with $|f(x_m)|=1$. This preserves the limit and stays in the ball. The functional $x\mapsto f(x_m)$ is contractive and its sign can be chosen separately for each saturating vector. Hence $|f((Sx)_m)|\le v(S)$ by convexity. Taking suprema proves the assertion.

To bound $v(T)$ from above let $\|x\|\le1$. We have $\|RTx\|\le r$. At each active extra coordinate $|Q_i(x)|=1$, the robust estimate gives $|Q_i(Tx)|\le r$. At each remaining coordinate $|Q_i(x)|<1$, continuity allows sufficiently small positive $t$ in the inequality $|Q_i(x)|+t|Q_i(Tx)|\le1+tr$. Finiteness gives one such $t$ for all coordinates. Thus $\|x\pm tTx\|\le1+tr$ for both signs. Applying any norming functional at a unit $x$ gives $v(T)\le r$. This proves the exact radius. The argument is formalized for arbitrary norming data in [NumericalActive.lean](../Lean/NumericalActive.lean).

## 4. Mean observations

For a version admitting strict interpolation use two vector means $y_L,y_R$ of norm at most one as in the accompanying affine construction. Set
\[
       \widetilde q_i=q_i(y_L)+\frac{w_{L,i}-w_{R,i}}{100000}.
\]
The perturbation has size at most $1/50000$. The constant order unit with $a=b=0$ and every $w_i=1$ preserves all five equations. The original cube of admissible observations is strictly inside the image of the two mean balls. Indeed one can use $a=b=0$ and opposite cube vectors in the two means, giving a cube enlarged by the factor $1+1/50000$. Use the output constant $Uy_L$ on both components. The perturbation vanishes there, so the robust estimate of Section 2 gives the same radius bound. A constant input $e_a$ still yields norm one.

The mean conditions can be imposed on scalar continuous functions only at the level of their integrals. Embed $Y$ in $\ell_\infty^{20}$ by the twenty functionals $\pm a\pm b+w_j$. Requiring the vector of averages to belong to this subspace leaves point values freely interpolable. The surrounding affine argument then gives the same upper bound in a system with simplex finite-dimensional faces. The interpolation and affine realization are proved in [NumericalMeanFive](../Lean/NumericalMeanFive.lean) and [NumericalRealization](../Lean/NumericalRealization.lean).

## 5. Related work and verification

The convergent-sequence construction has antecedents. In [Boyko, Kadets, Martín and Werner, Examples 3.1 and 3.3](https://page.mi.fu-berlin.de/werner99/preprints/miguelvovakostya.pdf#page=6), restrictions on limits yield spaces with numerical index one whose dual has smaller index. Here scalar observations at the limit enter the norm, and the small numerical radius occurs on the original space. The five-coordinate inequality and the particular constants above were not identified in the search. This does not establish priority or optimality.

The theorem named **Five.five_constraints** in [NumericalFive.lean](../Lean/NumericalFive.lean) supplies the Banach space and index interval. **Five.nilpotent_witness** gives the exact radius and vanishing third power. **Five.robust_active** verifies the error allowance. The parametric table is a paper argument. [NumericalRankTwo](../Lean/NumericalRankTwo.lean) supplies the exact rank for the two minimizing operators.
