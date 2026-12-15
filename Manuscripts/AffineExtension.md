# Affine extension on faces and the numerical index

Research draft for independent scrutiny. All vector spaces in this note are real. The proofs are independent of the Mahler volume conjecture and its equality statement.

## 1. The restriction theorem

For a compact convex set $K$, let $A(K)$ denote the space of continuous real affine functions, with the supremum norm, and set
\[
   E(K)=\{f\in A(K):0\le f\le1\}.
\]
For a polytope $P$ consider the following property.

**(E)** Every member of $E(F)$ on every nonempty face $F$ extends to a member of $E(P)$.

Condition (E) passes to faces by restriction. Rescaling an interval shows that this is equivalent to extending each affine function on each face without enlarging its range. On a polytope it is enough to test the facet inclusions of all faces.

**Theorem 1.** If $P$ satisfies (E), the extreme points of $E(P)$ are exactly the affine functions taking only the values $0,1$ on vertices. Moreover every such function on a face extends to one of this kind on $P$.

**Proof.** Binary values imply extremality since each such value is extreme in $[0,1]$, and values on vertices determine an affine function. Conversely, use induction on dimension. For an extreme $f$, put $F=f^{-1}(0)$ and $G=f^{-1}(1)$. The two sets together affinely span $P$. Otherwise a nonzero affine function $u$ vanishing on both lets us perturb $f$ to $f\pm\epsilon u$ in $E(P)$ for small $\epsilon>0$, by finiteness of the vertex set.

Suppose a vertex $v$ has $t=f(v)\in(0,1)$. Both $F$ and $G$ are then nonempty. For any facet $H$ through $v$ missing at least one point of $F$ and at least one point of $G$, the extension of $f|_H$ in $E(P)$ is unique. Indeed it can differ from $f$ only by a multiple of an affine slack of $H$, which is strictly positive off $H$. Either sign of a nonzero multiple violates one endpoint constraint. This uniqueness and (E) imply $f|_H$ is extreme. If it were a midpoint of distinct effects on $H$, extend both and take their midpoint, which must equal $f$ by uniqueness. Induction now contradicts $f(v)=t$. For a point the induction starts with the interval $[0,1]$ itself.

Thus every facet through $v$ contains all of $F$ or all of $G$. Since $F\cup G$ affinely spans $P$, write
\[
                v=(1-t)p+tq,\qquad p\in\operatorname{aff}F,\quad
                  q\in\operatorname{aff}G .
\]
Indeed in an affine expression for $v$ the coefficients on $G$ sum to $t$ by evaluation of $f$. Each supporting hyperplane through $v$ belonging to a facet contains one of $p,q$, hence both. Their intersection in the affine hull is $\{v\}$, forcing $p=q=v$, a contradiction.

Finally, the preimage of an extreme point of $E(F)$ under restriction is a nonempty face of $E(P)$, hence contains an extreme point. This proves the extension assertion. $\square$

A particularly useful contrapositive is constructive. Starting at any extreme effect taking an intermediate value at a vertex, one can descend through facets containing that vertex on which the effect remains extreme and has unique extension, until a restriction map on effects fails to be onto. The failure can be witnessed by an extreme effect on the smaller face. The spanning argument above ensures that a suitable facet exists at each successful step.

**Corollary 2.** Every facet slack normalized by its maximum is binary on vertices. The centrally symmetric polytope
\[
              T(P)=\operatorname{conv}\{\pm(1,x):x\in P\}
\]
is also two-level, meaning that all vertices lie in a facet hyperplane or in one parallel hyperplane for each facet.

**Proof.** The normalized slack is extreme since the zero facet and a maximizer affinely span the space. The dual unit ball of $A(P)$ is $T(P)$ in evaluation coordinates. The primal unit ball is $2E(P)-1$. Every extreme point of the latter therefore evaluates to $\pm1$ at every extreme point of the former. $\square$

For a Banach space $X$, write
\[
 v(T)=\sup\{|\phi(Tx)|: \|x\|=\|\phi\|=1,\ \phi(x)=1\},\qquad
 n(X)=\inf_{\|T\|=1}v(T).
\]
In the terminology of [McGregor's theorem, restated in Theorem 1.9 of *Spear operators between Banach spaces*](https://www.ugr.es/~mmartins/Curriculum/Papers/pre2016_SpearOperators.pdf), the conclusion of Theorem 1 says $n(A(P))=1$. The implication to numerical index one is also elementary. For each vertex $y$, the ball of $A(P)$ is the convex hull of the two slices $g(y)=\pm1$. Testing $T$ on their union gives $v(T)\ge\|T^*\delta_y\|$, and maximizing over $y$ proves equality with $\|T\|$.

### Connection with the flag bound and limits of the converse

By the facet recursion in **mahler.md** and the one-step extension argument in **Hanner.md**, condition (E) is equivalent to equality in [Winter's flag bound, Theorem 1](https://arxiv.org/pdf/2610.09990). For the reverse implication, given the range-preserving extension on a facet, any other extension differs by a multiple of its positive slack. Depending on the sign, the minimum or the maximum is still attained on that facet. Apply this on every face. In particular Theorem 1 reduces Winter's unrestricted equality problem to a class of two-level polytopes.

The converse from numerical index one fails already for $P=\operatorname{STAB}(P_4)$. To see this without any Banach space classification, let $f$ be an extreme effect and, replacing $f$ by $1-f$ if needed, write $f(x)=a+z\cdot x$. The following argument works for any graph with an integral clique description of its stable-set polytope. Downward closure gives $h_P(z_+)\le1-a$ and $h_P(z_-)\le a$, with $z=z_+-z_-$. The positive anti-blocker is the convex hull of clique indicators by separation and downward closure. Thus $f$ is a convex combination of clique sums $x\mapsto\sum_{i\in C}x_i$ and one minus such sums, allowing the empty clique. Each is binary. The path has the claimed clique description by bipartite rounding. Yet the facet $x_2+x_3=1$ has the binary effect $x_1+x_4$, which has no extension in $E(P)$. Adding $c(1-x_2-x_3)$ requires both $c\ge0$ at zero and $c\le-1$ at $e_1+e_4$.

There is a useful finite arithmetic consequence. A binary effect is a sum of normalized facet slacks with mutually disjoint supports on vertices. Indeed its zero set, unless empty, lies in a facet whenever the effect is nonzero. The normalized slack of such a facet is bounded by the effect at every vertex. Subtract that slack and repeat with strictly smaller support. For the constant one on a positive-dimensional polytope start with any facet. Equivalently, all binary functions on vertices that are affine admit this decomposition. This does not assert uniqueness.

## 2. A local-to-global theorem for real Banach spaces

The next argument only needs finite families of quotients. It also gives a quantitative estimate when the dual functionals involved are not norm dense.

**Theorem 3.** Let $D\subset S_{X^*}$ be norming, so that $\|x\|=\sup_{d\in D}|d(x)|$, and put $L=\overline{\operatorname{span}}^{\|\cdot\|}D$. Suppose that for every finite $S\subset D$ there is a linear $R:X\to Y$ onto a finite-dimensional space, with the following properties.

* $R(B_X)=B_Y$.
* For each $d\in S$ there is $\widehat d\in S_{Y^*}$ with $d=\widehat d R$ and $|\widehat d(y)|=1$ for every extreme point $y$ of $B_Y$.

For any bounded operator $T$ one then has
\[
 v(T)\ \ge\ \sup_{d\in D}\left(\|T^*d\|-2\,\operatorname{dist}(T^*d,L)\right).
 \tag{1}
\]
In particular $v(T)=\|T\|$ whenever $T^*D\subset L$. If $L=X^*$, then for each $d\in D$ the unit ball is the norm-closed convex hull of its two slices $d(x)=\pm1$, and $n(X)=1$.

**Proof.** Fix $d\in D$. Write $U_d=\{x\in B_X:|d(x)|=1\}$. For $u$ a finite linear combination of elements of $D$, apply the hypothesis to its labels together with $d$. Then $u=\widehat uR$. Choose an extreme point of $B_Y$ maximizing $\widehat u$ and lift it to the unit ball. This proves
\[
       \sup_{x\in U_d}u(x)=\|u\|\qquad(u\in L)
\]
by norm continuity. For $w\in X^*$ the same supremum is at least $\|u\|-\|w-u\|\ge\|w\|-2\|w-u\|$. Take $w=T^*d$ and use the norming pair $(x,\pm d)$ on $U_d$ to obtain (1). The final convex-hull statement follows by Hahn–Banach separation. $\square$

**Corollary 4.** Let $K$ be a compact convex set in a real Hausdorff locally convex space. Suppose every finite subset of $\operatorname{ext}K$ is contained in a finite-dimensional polytope face $F$ of $K$, and every effect on any such face or its subface extends to $K$. Put $X=A(K)$ and $D=\{\delta_y:y\in\operatorname{ext}K\}$. Then (1) holds. If the states are in the norm-closed convex hull of these evaluations in $A(K)^*$, the space $A(K)$ is almost-CL and has numerical index one.

**Proof.** The restriction to $F$ sends the closed unit ball onto that of $A(F)$. Apply Theorem 1 to $F$, since its subfaces also admit extension. Every member of the given finite set is a vertex of $F$. Theorem 3 now applies, since the extreme points norm continuous affine functions by Krein–Milman. To see the last assertion, the dual unit ball is the convex hull of $\{\pm\delta_y:y\in K\}$, by weak-star compactness of this convex hull and separation. Its extreme points are among $\pm D$. Every maximal convex subset of $S_X$ is the face where some extreme dual functional takes value one. Indeed the sets of functionals in the dual ball norming finitely many prescribed members have the finite intersection property by taking their average. Use weak-star compactness, then take an extreme point of the resulting nonempty face. Thus the last convex-hull conclusion of Theorem 3 is precisely the almost-CL property. $\square$

For the terminology and earlier implications see [Boyko, Kadets, Martín and Werner, §2](https://www.ugr.es/~mmartins/Curriculum/Papers/2007-BoyKadMarWer.pdf). Related affine extension theorems include those for [split faces](https://msp.org/pjm/1972/42-1/pjm-v42-n1-p01-p.pdf) and [domination conditions](https://msp.org/pjm/1970/35-1/pjm-v35-n1-p03-s.pdf). Here the hypothesis is specifically preservation of the scalar unit interval, without prescribed values on a complementary face.

## 3. A failure of unrestricted passage to infinite dimension

Even when all finite-dimensional faces are simplices and admit simultaneous interpolation with norm one, the conclusion $n(A(K))=1$ can fail.

**Theorem 5.** There is a compact metrizable convex $K$ satisfying the finite-face hypotheses of Corollary 4 with
\[
                        n(A(K))\le 3/5.
\]
Thus the norm-density issue is substantive.

**Proof.** Let $M$ be the disjoint union of an isolated point $y$ and two copies $U,V$ of the unit interval. Let $\mu,\nu$ be Lebesgue probability measures on the respective intervals, and put
\[
 X=\left\{f\in C(M,\mathbb R): f(y)=\tfrac43\int_U f\,d\mu-\tfrac13\int_V f\,d\nu\right\}.
\]
It contains the constant one. Let $K=\{\phi\in B_{X^*}:\phi(1)=1\}$ in the weak-star topology. This is compact metrizable since $X$ is separable. Every member of $K$ is the restriction of a probability measure on $M$, by Hahn–Banach and the measure representation theorem. The canonical embedding $X\to A(K)$ is an onto isometry. Indeed it is isometric by point evaluations, and its closed image cannot be proper. Otherwise a signed measure on $K$ would annihilate the image but not some continuous affine function. The two parts have equal mass by constants and the same barycenter by the annihilation, so also integrate every continuous affine function equally. The barycenter here is simply the integral of evaluations on $X$, and the affine integral identity follows by weak approximation by finite probability measures.

On any finite subset of $M$ prescribe arbitrary values in $[-1,1]$, prescribing zero at $y$ if it was omitted. These values are realized by a member of $B_X$ with strict inequality in modulus at all other points. On $U,V$ start with constants $c,-c$ and adjust by disjoint continuous bumps about the prescribed points, interpolating with weights in $[0,1]$ that equal one only at the prescribed centers. Choose the total lengths of their supports sufficiently small that at $c=\pm1$ the right side of the defining equation exceeds one or is below minus one respectively. This is possible since the unmodified values there are $\pm5/3$. Interpolate in $c$ to find a solution with $|c|<1$.

Consequently any finite set of evaluations is linearly independent, and its convex hull is an exposed simplex face, by prescribing one on that finite set. The barycentric representation by probabilities shows that the extreme states are exactly the point evaluations. Indeed the continuous evaluation map has compact image, and an extreme barycenter is supported on that state alone. Every finite-dimensional face has only finitely many extreme points by independence. More explicitly, a face of finite dimension is compact here because a face equals $K$ intersected with its affine hull, by taking a relative interior point, and a finite-dimensional affine subspace is closed. Its extreme points are extreme in $K$, so it is the indicated simplex. Interpolation proves all the required extension properties.

Let $\sigma$ be $1$ and $-1$ on the two halves of $U$, and define $\lambda(f)=\int_U\sigma f\,d\mu$. This functional has norm one by approximating the sign function in $L^1$ with continuous antisymmetric functions bounded by one, taking value zero on $V$ and at $y$. Let $g(y)=1$, $g|_U=3/5$, $g|_V=-3/5$. Then $g\in S_X$ and $Tf=\lambda(f)g$ is an operator of norm one.

If $\|f\|=\|\phi\|=\phi(f)=1$ and $|f(y)|<1$, any norm-one representing signed measure for $\phi$ is supported on $\{|f|=1\}$ and gives zero mass to $y$. Thus $|\phi(g)|\le3/5$. If $|f(y)|=1$, then $|\int_U f\,d\mu|\ge1/2$. The bound
\[
          |\lambda(f)|+\left|\int_U f\,d\mu\right|\le1
\]
follows by adding and subtracting the integrals on the two halves of $U$. Hence $|\lambda(f)|\le1/2$ in this case. It follows that $v(T)\le3/5$, as claimed.

In this example $\mu|_X$ stays a positive distance from the span of point evaluations. The annihilator of $X$ is generated by $\delta_y-\frac43\mu+\frac13\nu$. The continuous part of every representing measure for the difference of $\mu|_X$ and a finite linear combination of evaluations therefore has norm at least $\inf_c(|1-4c/3|+|c|/3)=1/4$. $\square$

The counterexample admits a small quantitative improvement. Replace $1/3$ by $b\in(0,1)$ and $4/3$ by $1+b$, with $g|_U=-g|_V=1/(1+2b)$. The same proof gives the upper bound $\max\{1/(1+2b),2b/(1+b)\}$. Taking $b=(\sqrt{17}-1)/8$ gives $(\sqrt{17}-3)/2$.

## 4. Scope

The finite-dimensional restriction theorem, its use in the equality problem and the local-to-global argument are candidate contributions. The standard Banach-space identifications, the earlier results linked above and the characterizations of numerical index one are background. The literature search is not a priority certification. No claim of a general nonsymmetric classification follows from the condition of numerical index one alone.

## 5. Lean verification of the finite mechanism

**AffineEffects.lean** checks the implication from the finite extremal-pair condition to binary values of every extreme effect, including the one-step extension, uniqueness, descent, and induction. The ambient model is a unital subspace of real functions on vertex labels, with face and facet predicates, positive facet slacks, and the explicit assumption that constants together with the slacks incident at a vertex span the functions restricted to its face. For affine functions on a polytope the last condition follows because a common kernel direction of all incident normals permits perturbing the vertex in both signs. The theorem **AffineExtension.Model.binary_of_cover** uses the condition that no two values of an affine objective strictly bracket its whole range on a facet. This follows from the generic extremal-pair property by perturbation.

The formal proof uses an alternative to the affine expression for $v$ in Theorem 1. On the active vertices $f=0,1$ and the chosen vertex $v$, consider those functions $u$ for which $fu$ is the restriction of a member of the ambient linear space. They form a subspace containing the constant one. When every facet through $v$ contains one endpoint face of $f$, its slack belongs to this subspace too, since its product with $f$ on the specified labels is either itself or zero. The spanning condition gives a representative of $f^2$ on those labels. It agrees with $f$ at all active vertices, hence throughout the face by extremality, forcing $f(v)^2=f(v)$.

The Banach-space applications and the counterexample in Sections 2 and 3 are proved in prose. The Lean statement does not construct the model from volume equality or establish numerical index one in Mathlib.
