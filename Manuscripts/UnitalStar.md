# The cost of preserving constants in affine extension

*Research note, 15 December 2026. The extension constants below concern linear right inverses of a specified restriction map. The final section records which statements have Lean proofs. No priority claim is made.*

## 1. A sharp law for every convex body

Let $K$ be a compact convex set of positive finite dimension, viewed in its affine hull. Write $A(K)$ for the real affine functions on $K$, with the supremum norm. For a face $K$ of a compact convex set $P$ in finite dimensions, let $\Lambda(K,P)$ be the minimum norm of a linear right inverse of restriction $A(P)\to A(K)$. Let $U(K,P)$ denote the minimum with the additional requirement $R1=1$. Both minima exist by elementary finite-dimensional compactness. A choice of an affine projection onto $\operatorname{aff} K$ gives a unital section, even when its image leaves $K$.

Write $s(K)$ for the Minkowski asymmetry, the least $s\ge1$ for which
$$
 -(K-c)\subseteq s(K-c)
$$
for some $c\in K$. The definition, dimension bound and simplex equality case are classical. See [Brandenberg, González Merino and Grundbacher, introduction](https://arxiv.org/pdf/2607.27041v2#page=1).

**Theorem 1.** For every $L\ge1$,
$$
 \max_{P:\ K\text{ a face},\ \Lambda(K,P)\le L} U(K,P)
   = \Phi(s(K),L),\qquad
 \Phi(s,L)=\frac{2s}{s+1}(L+1)-1.                              \tag{1}
$$
One extra dimension suffices to realize this maximum. For polytopal $K$ the maximizer may be taken polytopal.

**Proof of the upper bound.** Let $c$ be a Minkowski center and let $R$ have norm at most $L$. Define
$$
 R_c u= R(u-u(c)1)+u(c)1.
$$
This is a unital linear section. For $\|u\|\le1$ set $t=|u(c)|$ and $d=\|u-u(c)1\|$. Trivially $d\le1+t$. Also $d\le s(1-t)$, where $s=s(K)$. Indeed, change the sign of $u$ to arrange $u(c)=t$. Its upward deviation is at most $1-t$, and evaluating at $c-(x-c)/s$ bounds its downward deviation by $s(1-t)$. Consequently
$$
 \|R_cu\|\le Ld+t
 \le \max_{0\le z\le1}\bigl[L\min\{1+z,s(1-z)\}+z\bigr]
 =\Phi(s,L).
$$
The maximum occurs at $z=(s-1)/(s+1)$. The same argument works for real function systems with the supremum norm. The needed center is a unital linear functional $c$ satisfying $u(x)\le(s+1)c(u)$ for every nonnegative member $u$ and every coordinate $x$. For affine functions this is equivalent to the geometric condition by separation.

**Proof of sharpness.** Fix coordinates on $\operatorname{aff} K$. Take the convex hull $P_L$ of $(0,K)$ and $(1,-LK)$. Identify the bottom face with $K$. Every extension of a datum $u$ has top values
$$
                 v(1,-Lx)=b-Lu(x),\qquad x\in K.             \tag{2}
$$
Conversely each scalar $b$ defines an affine extension. The choice $b=0$ gives $\Lambda\le L$. A datum with range $[-1,1]$ gives $\Lambda\ge L$ by the top oscillation.

For a unital section $b$ is linear in $u$, with $b(1)=1+L$. Hence $b(u)=(1+L)u(c)$ for a unique $c\in\operatorname{aff} K$. Suppose the section has norm at most $\Phi(s,L)$. For an affine $f\ge0$ on $K$ write $M=\max_K f$. Apply (2) to $u=M-2f$ and evaluate at a maximizer of $f$. The upper norm bound gives
$$
 (1+2L)M-2(1+L)f(c)\le \Phi(s,L)M,
 \qquad M\le(s+1)f(c).
$$
Thus $c-(x-c)/s$ belongs to $K$ for every $x$ by separation, and $c\in K$ as well. Conversely every such center gives a section of that norm by the upper bound with $b=0$ before correction. This proves the exact threshold for every $s\ge1$. In particular $U(P_L)=\Phi(s(K),L)$ with the bottom face understood. If $s(K)>1$ this follows by strict monotonicity and continuity in $s$, and for $s(K)=1$ it follows from $U\ge\Lambda=L$. The minimizing sections correspond precisely to the Minkowski centers. $\square$

**Consequences.** A centrally symmetric face always has $U=\Lambda$. For an $n$-dimensional face the sharp dimension bound is
$$
          U+1\le \frac{2n}{n+1}(\Lambda+1).
$$
Equality forces the face to be a simplex. For every simplex equality holds in the example above. There is also a stability consequence. Put
$$
 \eta=n-\frac{U+1}{2\Lambda+1-U}.
$$
The denominator is positive by the dimension bound. Equation (1) implies $s(K)\ge n-\eta$. For $\eta<1$, [Brandenberg, González Merino and Grundbacher, Theorem 1.1](https://arxiv.org/pdf/2607.27041v2#page=2) gives the affine Banach–Mazur estimate
$$
 d_{\rm BM}(K,\Delta_n)\le1+\eta+\frac{\eta^2}{2(1-\eta)}.
$$
This last step uses their stability theorem directly.

### Allowing errors on constants

For $\delta\ge0$ let $U_\delta(K,P)$ be the minimum section norm subject to $\|R1-1\|\le\delta$. Then the **same** $P_L$ realizes the worst case for every tolerance. More precisely, for $s=s(K)$,
$$
 \max_{P:\ K\text{ a face},\ \Lambda(K,P)\le L} U_\delta(K,P)
 =U_\delta(K,P_L)=L+\frac{s-1}{s+1}(L+1-\delta)_+.           \tag{1a}
$$

For the upper bound, $\|R1-1\|\le L+1$ for any section of norm at most $L$. Mix $R$ and the corrected section $R_c$ with weight $(L+1-\delta)_+/(L+1)$ on the latter. Convexity of the norm proves the bound.

For the reverse implication assume $0\le\delta<L+1$. On the reflected pair let $t=b(1)$ in (2). Then $t\ge L+1-\delta>0$. Write $b(u)=t u(c)$ for the corresponding affine point $c$. Suppose the section norm is at most $L+\tau(L+1-\delta)$, where $\tau=(s'-1)/(s'+1)$ for any $s'\ge1$. As in the proof of Theorem 1, test on $M-2f$ at a maximizer of $f$. This gives
$$
 (t+L)M-2tf(c)\le [L+\tau(L+1-\delta)]M
 \le (L+\tau t)M.
$$
Thus $M\le(s'+1)f(c)$, forcing $s'\ge s(K)$. The assertion follows by continuity and the unconditional lower bound $L$. For $\delta\ge L+1$ the choice $b=0$ already attains $L$.

When $s(K)>1$ and $\delta<L+1$, every optimizer on the reflected pair has $t=L+1-\delta$. Indeed, if $t$ were larger the same argument would yield the strictly smaller coefficient $\tau(L+1-\delta)/t$ and hence a strictly smaller admissible asymmetry. The optimal sections therefore correspond exactly to Minkowski centers even at positive tolerance.

## 2. An exact formula for the local simplex class

Assume the hypotheses of [A local simplicial condition and a sharp relative gap](SimplexStar.md). Thus the vertices of $P$ are partitioned into $m$ blocks $B_j$ of equal size $p$. A vertex array is affine precisely when it has the same sum in each block. Fix any nonempty proper face $G$, identifying it with its vertex set inside sums. Put
$$
 b_j=|B_j\cap G|,\qquad h_j=p-b_j\ge1,\qquad
 c_j(u)=\sum_{i\in B_j\cap G}u_i.
$$
The face is a simplex. A linear extension assigns a common block sum $\sigma(u)$ to every datum $u\in\mathbb R^G$. Unitality requires $\sigma(1)=p$.

**Theorem 2.** The bound $U(G,P)\le a$ holds exactly when
$$
 a\ge1,\qquad
 \sum_{j=1}^m \left(p-\frac{a+1}{2}h_j\right)_+ \le p.        \tag{3}
$$
Equivalently, after ordering $h_1\le\cdots\le h_m$,
$$
 U(G,P)=\max\left\{1,\
  \max_{1\le k\le m}\left(\frac{2p(k-1)}{h_1+\cdots+h_k}-1\right)\right\}.  \tag{4}
$$
In contrast, the unrestricted linear cost in [Section 5 of the companion note](SimplexStar.md#5-restriction-to-arbitrary-faces) only requires pairs of blocks for $m\ge2$.

**Necessity.** Let $J$ be any nonempty set of block indices. Partition $G$ into sets $T_j$, $j\in J$, allowing empty sets, with $G\cap B_j\subseteq T_j$. Assign the remaining vertices arbitrarily. Put $f_j=\mathbf 1_{T_j}$. Every prescribed value of $f_j$ on its own block is one. Because $\|1-2f_j\|\le1$ and $R1=1$, every missing value of $Rf_j$ is at least $(1-a)/2$. Hence
$$
 \sigma(f_j)\ge b_j+\frac{1-a}{2}h_j=p-\frac{a+1}{2}h_j.
$$
Summing over $J$ gives a left side of $p$. Choosing all positive terms proves (3), including the trivial case when there are none. For fixed $k=|J|$, the strongest inequality uses the $k$ smallest omissions, proving the equivalence with (4).

**Sufficiency.** Let $w_j=(p-(a+1)h_j/2)_+$. Then $0\le w_j\le b_j$. Fix $i_0\in G$ and use
$$
 \sigma=\sum_{b_j>0}\frac{w_j}{b_j}c_j+
                \left(p-\sum_j w_j\right)\delta_{i_0}.
$$
This positive functional has mass $p$. Removing the contribution of block $j$ leaves a positive functional of mass $p-w_j$, so
$$
 \|\sigma-c_j\|_1\le p-w_j+b_j-w_j\le a h_j.
$$
Assign $(\sigma(u)-c_j(u))/h_j$ to every missing vertex of block $j$. This gives a linear extension of norm at most $a$ and extends the constant one to itself. $\square$

## 3. Endpoints and separation

At $a=1$ the summands in (3) are $b_j$. Thus $U=1$ exactly when $|G|\le p$. This is also exactly the affine retraction condition. A unital contraction is positive by applying it to $1-2f$ for $0\le f\le1$. The images of the barycentric coordinates therefore define an affine map into the face fixing it pointwise. Conversely an affine retraction gives a unital contraction by composition.

For a facet every $h_j=1$, so
$$
 U=\max\{1,2p(1-1/m)-1\}.
$$
For the $m$-dimensional cross-polytope, $p=2$ and $m\ge2$. On each facet,
$$
        \lambda=\Lambda=1,\qquad U=3-\frac4m.
$$
These are the sharp examples of Theorem 1 with $L=1$ and an $(m-1)$-simplex. The unrestricted optimum is contractive even though the optimal unital norm tends to three. For two blocks the tests in (4) consist solely of the trivial one-block test and the pair test, so $U=\Lambda$ for every face in that family.

## 4. Verification and scope

The Lean files use real affine data, with equality of extensions measured on the generating vertices. Absolute maxima on their convex hulls agree with the maxima on those vertices. The domain for the local simplex class is the full space of values on the face by `StarData.face_simplex`.

- [WinterUnital](../Lean/WinterUnital.lean) defines the unital extension problem and proves all subset inequalities.
- [WinterUnitalStar](../Lean/WinterUnitalStar.lean) proves the constructive converse, (3) and the equivalent unsorted form of (4) over all nonempty subsets.
- [WinterUnitalEndpoints](../Lean/WinterUnitalEndpoints.lean) proves the norm-one retraction equivalence for actual hulls, the facet formula and the two-vertex block endpoint.
- [WinterMinkowskiLift](../Lean/WinterMinkowskiLift.lean) proves the general function-system upper bound of Theorem 1.
- [WinterMinkowskiSharp](../Lean/WinterMinkowskiSharp.lean) recovers a center from any unital section on the reflected pair, in the order formulation.
- [WinterMinkowskiBody](../Lean/WinterMinkowskiBody.lean) identifies these centers in finite dimensions by separation and proves that the function system on the reflected pair consists exactly of the restrictions of real affine functions.
- [WinterMinkowskiHull](../Lean/WinterMinkowskiHull.lean) proves that the bottom is exposed, tests the sup norm on the two layers, and gives both threshold equivalences for every compact convex $K$ with at least two points. The formal statements use existence at a specified norm and asymmetry bound, so no choice of a minimizing center is needed.
- [WinterMinkowskiProfile](../Lean/WinterMinkowskiProfile.lean) proves the general construction, sharp threshold equivalence for $0\le\delta<L+1$, and the endpoint $\delta\ge L+1$. The optimizer characterization in the preceding paragraph is a paper corollary.

The stability application is a paper argument using the cited external theorem. The order-unit interpretation and interpolation formulas warrant a separate review of prior work before any originality claim.
