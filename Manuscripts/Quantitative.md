# A gap and sharp dimension bounds for affine extension on two-level polytopes

*Research note, 15 December 2026. The results below are mathematical proofs. The last section distinguishes them from the Lean statements and records the scope of the priority check.*

## 1. The two constants

A polytope is the convex hull of a nonempty finite set in a real affine space. All dimensions and affine functions are intrinsic to its affine hull. A **two-level polytope** is one in which, for every facet, all vertices outside the facet lie in one parallel hyperplane. Equivalently each facet has an affine slack equal to zero on it and one on every other vertex. Such a slack is unique. A point is two-level by convention.

Write $A(F)$ for real affine functions on $F$, with the supremum norm, and $E(F)$ for the interval of effects $0\le f\le1$. For a nonempty face $F$ of $P$, define
\[
  \lambda(F,P)=\max_{\|f\|_F\le1}\min_{g|_F=f}\|g\|_P,\qquad
  \omega(F,P)=\max_{f\in E(F)}\min_{g|_F=f}\operatorname{osc}_P(g),
  \qquad \operatorname{osc}_P(g)=\max_P g-\min_P g.
\]
The second quantity is zero on a point. In taking the maximum over faces, include $P$ and put
\[
  \lambda(P)=\max_F\lambda(F,P),\qquad
  \omega(P)=\max\{1,\max_F\omega(F,P)\}.
\]
The minima are attained by finite-dimensional linear programming. Each minimum is convex in the prescribed function, so the maxima can be taken on extreme functions. These constants allow separate choices of extension for each function. A simultaneous linear right inverse is a different problem.

Clearly $1\le\omega(P)\le\lambda(P)$ by centering $f$ as $2f-1$. The condition $\lambda(P)=1$ says exactly that every effect on every face extends to an effect on $P$. The equivalence with $\omega(P)=1$ follows by first treating effects of full range $[0,1]$, then rescaling. We call such a polytope *sharp*. This is the extension formulation of equality in [Winter's flag inequality](https://arxiv.org/abs/2610.09990) established in the accompanying work. The Hanner-face interpretation uses the geometric classification separately. The arguments below that concern extension require no Hanner classification.

**Gap and dimension theorem.** For every two-level $d$-polytope $P$,
\[
 \boxed{\quad 1\le\omega(P)\le\lambda(P)\le\max\{1,\lfloor d/2\rfloor\}.\quad} \tag{1}
\]
If $P$ is not sharp then $\omega(P)\ge2$. The gap is witnessed by just two normalized facet slacks on a face and their sum. All integer values from 1 through the bound occur with $\omega=\lambda$ in each dimension, even among examples with numerical index $n(A(P))=1$. In particular every two-level polytope of dimension at most three is sharp, and in dimensions four and five the only possible values are 1 and 2.

## 2. The exact local certificate

The following condition uses only vertex-facet incidence in individual faces. In the order $(h,a,b)$ of three distinct normalized facet slacks on a face $Q$ of $P$, require the vertex patterns
\[
  \begin{array}{c|ccc}
  &h&a&b\\\hline
  &0&0&0\\
  &0&1&0\\
  &0&0&1\\
  &1&0&0\\
  &1&1&1
  \end{array}
  \qquad\text{and forbid}\quad (0,1,1).                           \tag{2}
\]
There are no conditions on $(1,0,1)$ or $(1,1,0)$. The forbidden pattern must be absent on **all** vertices of $Q$.

**Certificate theorem.** A two-level polytope fails to be sharp if and only if some nonempty face $Q$, possibly $P$ itself, has (2). The three rows can all be chosen as restrictions of actual normalized facet slacks of $P$. If $Q$ is inclusion-minimal among nonsharp faces and $H$ is any facet of $Q$ on which extension to $Q$ fails, one may prescribe the row $h$ defining $H$. There is an effect on $H$ of exact minimum extension oscillation 2 on both $Q$ and $P$. Its centered version has exact minimum extension norm 2 on $Q$.

We give the details, since a condition on a submatrix alone would miss the absent-pattern requirement.

**Inheritance and lifting.** Every facet $J$ of a face $F$ is the intersection of $F$ with some facet of $P$ which does not contain $F$. Indeed intersect all facets of $P$ containing $J$. Their intersection is $J$, so one misses a point of $F$. Its intersection with $F$ is proper and contains $J$, hence equals $J$. Restriction of the normalized slack gives precisely the normalized slack of $J$ on $F$, because vertices of a face are vertices of the original polytope. Thus two-levelness is hereditary. For a facet $F$ of $P$ the lifting facet is the other facet through the ridge $J$.

**Binary effects.** If $F$ is sharp then every extreme point of $E(F)$ is binary on vertices. Here is the argument. For an extreme $f$, the union of the zero and one faces affinely spans $F$, since otherwise a small affine perturbation vanishing there works in both signs. If $0<f(x)<1$ at a vertex $x$, both endpoint faces must be nonempty. A facet through $x$ missing a point of each endpoint face gives uniqueness of extension of the restriction of $f$ back to $F$. Indeed every difference of extensions is a multiple of the facet slack, and either nonzero sign violates one endpoint constraint. The restriction is then extreme, because midpoint decompositions lift by sharpness and have the unique midpoint $f$. Induction on dimension rules this out. In the remaining case every facet through $x$ contains an entire endpoint face. Since their union spans, write $x=(1-f(x))p+f(x)q$ with $p,q$ in the affine hulls of the zero and one faces respectively, by grouping affine coefficients. Each facet hyperplane through $x$ contains one of $p,q$, hence both. Their common intersection is $\{x\}$, which is impossible. This proves the binary assertion, with the point as base case. In particular it applies to Hanner faces by the sufficient direction of the extension theorem.

A nonconstant binary effect $f$ on a two-level polytope is a sum of normalized facet slacks with pairwise disjoint positive supports on vertices. Choose any facet containing its nonempty zero face. Its slack is bounded above by $f$ on vertices. Subtracting leaves a binary effect with strictly smaller positive support and still with a zero. Repeat until the remainder is zero. This proof uses no uniqueness of the decomposition.

**Necessity.** Sharpness passes to faces by extending to $P$ and then restricting. Conversely, if all the immediate facet restrictions throughout the face lattice are onto on effects, extend along a saturated chain. Thus an inclusion-minimal nonsharp $Q$ has some failed facet $H$. For any such $H$, all its effects are convex combinations of binary effects by the preceding argument. Since restriction is affine, some binary $f$ on $H$ fails to extend to an effect on $Q$. Constants extend, so $f$ is nonconstant.

Decompose $f$ into disjoint slacks and lift each slack to $Q$. Denote their sum on $Q$ by $G$ and put $h=0$ on $H$, $h=1$ on the remaining vertices. All extensions of $f$ to $Q$ have the form $G+c h$ since $H$ is a facet. A shift placing all off-facet values in $[0,1]$ exists precisely when their oscillation is at most one. These values are integers. At maximizing and minimizing off-facet vertices $y,z$ we therefore have $G(y)-G(z)\ge2$. At least two distinct lifted rows $a,b$ have values 1 at $y$ and 0 at $z$. Their supports on $H$ are disjoint and each is nonempty. An original zero of $f$ gives $(0,0,0)$. These observations give all of (2).

**Sufficiency and exact size.** Let $H=\{h=0\}\cap Q$. Then $f=(a+b)|_H$ is binary with both values attained. Every extension to $Q$ has off-facet values differing by 2 at the last two vertices of (2). The original sum has range in $[0,2]$ on $Q$ and, by lifting both rows, also on $P$. The minimum extension oscillation is therefore 2 on both. On $Q$,
\[
                 2(a+b)-1-h
\]
extends $2f-1$ with norm 2, and no smaller norm can accommodate an off-facet difference of 4. For an extension of $f$ into $[-\epsilon,1+\epsilon]$ this is exactly the threshold $\epsilon=1/2$. No assertion of exact centered norm 2 on the larger ambient $P$ is needed.

The five required rows project into three coordinates as a small obstruction. They need not themselves be a face. The conclusion is stronger than finding an arbitrary violation by solving one linear program per pair. It can be checked by scanning triples of facet rows on the given face lattice. The examples in [StableGap.md](StableGap.md) explain why a test restricted to a fixed depth cannot serve this purpose in all dimensions.

## 3. An upper bound for every face

Let $F$ have dimension $m\ge1$. Write its normalized facet slacks as $s_j$. Every affine function nonnegative on $F$ is a nonnegative linear combination of these slacks. To see this, evaluate affine functions at any relative interior point to see that their finitely generated slack cone is closed. More directly, if $u$ is outside that cone, finite-dimensional separation supplies a linear functional on affine functions nonnegative on every slack and negative on $u$. Add a sufficiently small positive multiple of evaluation at an interior point if needed. In coordinates based there the functional is $g\mapsto r g(0)+\ell_g(v)$, where $\ell_g$ is the linear part. Boundedness rules out $r\le0$ for a nonzero such functional, since all slack linear parts would be nonnegative along $v$, giving an unbounded ray if $v\ne0$. With $r>0$ one gets a positive multiple of evaluation at $v/r\in F$, a contradiction.

For $f\in E(F)$ choose nonnegative coefficients
\[
 f=\sum_j\alpha_j s_j,\qquad 1-f=\sum_j\beta_j s_j,\qquad
 A=\sum_j\alpha_j,\quad B=\sum_j\beta_j .
\]
Lifting each slack to $P$ gives affine extensions $L,R$ of $f,1-f$ with $0\le L\le A$ and $0\le R\le B$. Thus $f$ has an extension of oscillation at most $\min(A,B)$ by taking either $L$ or $1-R$.

Fix $m+1$ affinely independent vertices of $F$. Each nonzero slack is one at some selected vertex, since vanishing on all of them would make it identically zero. Summing the identity $f+(1-f)=1$ at these vertices gives
\[
                    A+B\le m+1.                                  \tag{3}
\]
If $F$ is not a simplex then $A+B\le m$. Indeed, some selected vertex has no slack supported on it alone among the selected vertices. Otherwise every barycentric coordinate of this simplex is a nonnegative slack on $F$, forcing $F$ inside the simplex. At that selected vertex active coefficients sum to one, and all active slacks have been counted at least twice. This accounts for one whole unit of loss in (3).

For the norm bound, rescaling to effects of full range suffices. Indeed any $u$ of norm at most 1 is either constant or has the form $c+r(2f-1)$ with $f(F)=[0,1]$, $r>0$, $|c|+r\le1$. Now $A,B\ge1$. For $0\le t\le1$, the function
\[
               t(2L-1)+(1-t)(1-2R)
\]
extends $2f-1$ with norm at most
\[
      \max\{1+2t(A-1),\ 1+2(1-t)(B-1)\}.
\]
Equalizing the terms gives $1+2(A-1)(B-1)/(A+B-2)\le (A+B)/2$, and when $A=B=1$ the bound is immediate. This proves $\lambda(F,P)\le(m+1)/2$, improved to $m/2$ for a nonsimplex. These estimates are sufficient for all proper faces except possibly a simplex facet when $d$ is odd.

For a facet of a two-level polytope the norm and oscillation constants agree when $m\ge1$. For any full-range effect, the off-facet values can be centered independently by a multiple of the height slack. Thus the minimum oscillation of its extension is the larger of 1 and the off-facet oscillation. The minimum norm of an extension of $2f-1$ is the same number. On a simplex facet it suffices to test binary functions, by convexity. The barycentric coordinates give $A$ equal to the number of ones and $B$ equal to the number of zeros. The smaller count is at most $\lfloor d/2\rfloor$. This finishes (1), since a point admits constant extension and $P$ itself has constant one.

## 4. Even dimensions and sharp examples

Suppose $d=2k\ge4$. Equality $\lambda(P)=k$ occurs precisely when there is a simplex facet with vertices $p_1,\ldots,p_{2k}$ and two off-facet vertices $y,z$ such that, after reordering,
\[
          y-z=\sum_{i=1}^k p_i-\sum_{i=k+1}^{2k}p_i .              \tag{4}
\]
In particular $\lambda(P)=k$ here forces $\omega(P)=k$.

Indeed, the preceding proof excludes every proper face except a simplex facet. Test a binary effect on such a facet with extension constant $k$. It has $k$ ones and $k$ zeros. Choose normalized lifts $s_i$ of the barycentric coordinates. For the sum of the first $k$ slacks to have off-facet oscillation $k$, all of them are one at a common vertex $y$ and zero at another vertex $z$. The sum of all $2k$ slacks is constant off the facet since it is one on the facet. The other $k$ slacks therefore take the opposite values on $y,z$. The difference $y-z$ lies in the direction space of the facet. Its barycentric coordinates as a vector of total coefficient zero are exactly those in (4). Conversely (4) forces an off-facet difference of $2k$ for every extension of the sign function on this partition, proving the norm bound from below. The $2k+2$ points in (4) form a spanning affine circuit, since the simplex and one outside point are independent and every coefficient is nonzero.

For an example in dimension $2k$ let $x_1,\ldots,x_k$ index a clique and $y_1,\ldots,y_k$ an independent set. Join clique vertex $i$ to every independent vertex except $i$. Its stable-set polytope $P_k$ has the presentation
\[
  x,y\ge0,\quad \sum_i x_i\le1,\qquad y_j+\sum_{i\ne j}x_i\le1\quad(1\le j\le k).
\]
To realize these marginals choose clique vertex $i$ with probability $x_i$ and the empty clique otherwise. Vertex $j$ in the independent set is then available with probability $1-\sum_{i\ne j}x_i$. Include it conditionally with the needed probability, ignoring zero denominators. This proves the description. Every listed slack is binary on stable sets, so $P_k$ is two-level.

The facet $\sum_i x_i=1$ is the simplex on $(e_i,0),(e_i,e_i)$, and the complementary layer contains $(0,0)$ and $(0,\mathbf1)$. These are exactly the points in (4). The witness is $\sum_j y_j$ on the simplex. For $k=2$ the graph is the four-vertex path.

Pyramiding preserves both constants and two-levelness. On a face lying in the base, assign a suitable constant to the apex. On a face containing the apex and meeting the base, extend independently from the base part and keep the apex value. For oscillation preservation when the original effect has full range, the extending interval from a nonconstant base part can be shifted only if the base values remain fixed. A direct argument avoids this issue. If the base part has range $[a,b]$, its extension can have range of length at most $(b-a)\omega(P)$ containing $[a,b]$. Adjoining one value from $[0,1]$ enlarges this length by at most $1-(b-a)$, so the total is at most $\omega(P)$. The reverse inequalities follow by restriction. Repeating gives every integer in (1) in each dimension. Taking a simplex supplies the value 1, including dimension zero.

These examples also separate extension loss from the numerical index of the affine function space. The presented stable-set polytopes have a clique-inequality description, and adding a universal vertex realizes a pyramid. For clarity, an effect $a+z\cdot x$ on any such stable-set polytope satisfies
\[
                    h_P(z_+)\le1-a,\qquad h_P(z_-)\le a
\]
by downward closure. The positive anti-blocker is the convex hull of clique indicators including the empty clique. Indeed that convex hull is downward closed by deleting elements from a random clique, and a separating direction may therefore be chosen nonnegative. Normalizing it by its maximum on cliques gives a point of $P$, proving the assertion. Decompose $z_+/(1-a)$ and $z_-/a$ in this hull whenever the coefficients are nonzero. This writes the effect as a convex combination of clique sums and their complements, all binary. Hence the unit ball of $A(P)$ is the convex hull of functions taking values $\pm1$ at every vertex. For a linear operator $T$ on $A(P)$ choose a maximizing such function and a vertex maximizing its image in absolute value. Signed evaluation at that vertex norms the input and tests the whole operator norm in the numerical radius. Consequently $n(A(P))=1$ throughout the family, even as $\lambda(P)$ tends to infinity.

## 5. A quantitative flag consequence

Write $\mathcal F(Q)$ for the number of maximal flags of nonempty faces, $W(Q)=(d!)^2|Q|\,|(Q-Q)^\circ|$ in the intrinsic $d$-space and $D(Q)=\mathcal F(Q)-W(Q)$. For each facet $H$ of a two-level polytope $Q$ define
\[
                 \eta(H,Q)=1-\frac{|\mathrm{res}_H E(Q)|}{|E(H)|}.
\]
Both volumes are taken in $A(H)$ with the same Lebesgue measure. A direct consequence of the two-level fibre identity in [the recursion note, equations (5) and (9)](mahler.md) is
\[
             \Delta(Q):=\sum_{H\text{ facet}}W(H)-W(Q)
                   =\sum_{H\text{ facet}}\eta(H,Q)W(H).           \tag{5}
\]
In fact, with bottom $H$, top $B$ and horizontal covector $u$, the admissible constant terms over $u$ form an interval of length $(1-w_H(u))_+$. This whole interval is extendable exactly when $w_B(u)\le1$, because a height tilt shifts its off-facet values freely. The volume ratio is thus the two-level fibre integral divided by $|B_H|/d$ in the notation of that note. Multiplication by $W(H)$ gives exactly its contribution to $W(Q)$.

**Volume loss.** For $M=\lambda(H,Q)>1$,
\[
                     \eta(H,Q)\ \ge\ (1-1/M)^d.                   \tag{6}
\]
Indeed for any two off-facet vertices $y,z$, the difference of the extended values at $y,z$ depends linearly only on the prescribed affine function on $H$. The maximum over the effect body of one of these difference functionals $\phi$ is $M$, by the facet formula in Section 3. Since $\phi$ kills constants, the body $E(H)$ is symmetric around $\mathbf1/2$ and the range of $\phi$ is $[-M,M]$. Every extendable effect lies in $|\phi|\le1$. Contract the half-body $\{\phi\ge0\}$ about a maximizer of $\phi$ by the factor $1-1/M$. The image lies in $\{\phi\ge1\}$. Reflection supplies the opposite cap, and the cutting hyperplanes have zero volume. This proves (6) without any regularity assumption on exposed vertices.

For a nonsharp two-level $n$-polytope $P$ choose any inclusion-minimal nonsharp face $Q$ of dimension $d$. Its proper faces are sharp, and (2) gives at least one facet with $M\ge2$. Hence
\[
  D(P)\ \ge\ c(Q,P)\,\frac{d!}{2^d}
       \ \ge\ \frac{(n-d)!\,d!}{2^d}
       \ \ge\ \frac{n!}{3^n},                                    \tag{7}
\]
where $c(Q,P)$ counts saturated chains from $Q$ to $P$. For the first step use $W(H)=\mathcal F(H)\ge d!$, (5), (6) and propagation of the defect. For the second, the interval above $Q$ is dual to the face lattice of an $(n-d-1)$-polytope if $d<n$, and has at least $(n-d)!$ flags. Both flag lower bounds also follow by induction from the lower bound on the number of facets. For the last inequality, $\binom nd 2^d\le3^n$. The first lower bounds can be summed over all minimal nonsharp faces, using the recursion tree and stopping at the first such face on each branch. At a given $Q$, the individual lower bounds (6) add with weights $W(H)$ over all bad facets. Bound (7) is not claimed optimal. In the graph subclass [the stable-set theorem](StableGap.md) gives a stronger sharp estimate.

## 6. A dual formula without the two-level hypothesis

Let $V$ be the vertices of any polytope and $I$ the vertices of a nonempty face. Let $\mathcal R(V)$ be the space of affine relations among these vertices, namely vectors $r$ with $\sum r_v v=0$ and $\sum r_v=0$. A circuit is a nonzero relation minimal for support, considered up to scaling. With subscripts denoting restriction to index sets, one has
\[
 \boxed{\displaystyle
 \lambda(F,P)=\max\left\{1,\max_{r\ \mathrm{circuit},\ r_{V\setminus I}\ne0}
  \frac{\operatorname{dist}_{\ell_1(I)}(r_I,\mathcal R(I))}
       {\|r_{V\setminus I}\|_1}\right\}.}                          \tag{8}
\]
An empty inner maximum is omitted.

To prove (8), for a fixed function $f$ on $I$ induced by an affine function, the remaining values $g$ must satisfy
$\langle r_{V\setminus I},g\rangle=-\langle r_I,f\rangle$
for every relation. This defines a consistent linear functional on the restricted relation space with its $\ell_1$ norm. The smallest possible norm of $g$ is its dual norm by Hahn–Banach. Including the prescribed values and then maximizing over $f$ gives the formula with all nonzero relations having a nonzero outside restriction. The numerator uses the quotient norm since the allowable values of $f$ form $\mathcal R(I)^\perp$. To reduce to circuits, intersect the relation space with the closed coordinate orthant of a given relation, setting its zero coordinates to zero. Every extreme ray is a circuit, since otherwise a small perturbation supported on a proper subset yields two distinct rays in the same orthant. Slicing by the sum of absolute values gives a compact polytope, so the relation is a sum of conformal circuits. The denominator adds and the numerator is subadditive. Terms supported inside $I$ do not affect either quantity. This proves (8).

## 7. Scope and related work

Extension from faces of compact convex sets has a long history. See [*Extensions of continuous affine functions*](https://msp.org/pjm/1970/35-1/pjm-v35-n1-p03-s.pdf) and [*On Banach space valued extensions from split faces*](https://msp.org/pjm/1972/42-1/pjm-v42-n1-p01-p.pdf). On the discrete side see [Aprile et al., *Slack matrices, k-products, and 2-level polytopes*](https://arxiv.org/abs/2106.12829). The recent [Higashitani–Padrol–Sanyal theorem](https://arxiv.org/abs/2605.22594) concerns Minkowski decomposition. The statements here concern extension loss quantified over all faces. The search to date did not identify (1), (2), or the combination (5)–(7) in this form. Priority remains open. The proof of (8) is included as a useful duality argument and carries no priority claim.

The [incidence criterion](Incidence.md) and local norm witness are formalized. [WinterCaps](../Lean/WinterCaps.lean), [WinterChainLoss](../Lean/WinterChainLoss.lean) and [WinterFlagGap](../Lean/WinterFlagGap.lean) verify the cap argument, propagation and the uniform $n!/3^n$ gap. The formal proof works with any witnessing pair and uses the flag deficit of the child as well as its volume loss, so a minimality choice is unnecessary. The dimension upper bound and even-dimensional criterion have also been formalized, with an additional gap in [ExtensionDimension](ExtensionDimension.md). The graph examples and circuit formula remain paper proofs.
