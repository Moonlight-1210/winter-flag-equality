# Facet recursion for Makai volume and equality in Winter's flag bound

**Research manuscript, 15 December 2026.** The arguments below are candidates for independent checking. Section 7 gives the exact scope of the accompanying Lean verification. No claim of publication, peer review or priority is intended.

## 1. Results and context

For a polytope $P$ of dimension $d$, use the Euclidean structure on its affine span and write
\[
 W(P)=(d!)^2|P|\,|(P-P)^\circ|,\qquad
 D(P)=\mathcal F(P)-W(P).
\]
Here $(P-P)^\circ$ is the polar in the parallel vector space, and $\mathcal F(P)$ counts maximal chains of nonempty faces, including $P$. A point has $W=\mathcal F=1$. These quantities are affine invariant. If $P=-P$, then $W(P)=2^{-d}(d!)^2|P|\,|P^\circ|$.

[Winter, Theorem 1 and Conjecture 3](https://arxiv.org/pdf/2610.09990) proved $D(P)\ge0$ and asked whether equality characterizes Hanner polytopes in the centrally symmetric setting and faces of Hanner polytopes in general. In this paper, a **generic** functional takes distinct values on distinct vertices. Say a polytope satisfies the *extremal-pair condition* if every facet contains at least one of the two extreme vertices of each generic linear functional.

**Theorem 1.** If $d>0$, then
\[
             W(P)\le\sum_{F\text{ facet of }P} W(F). \tag{1}
\]
Equality in (1) holds precisely under the extremal-pair condition on $P$. Consequently $D(P)=0$ if and only if every positive-dimensional face, including $P$, satisfies that condition. More quantitatively, for each $j\in\{0,\ldots,d\}$,
\[
 D(P)\ \ge\ \sum_{\dim Q=j} c(Q,P) D(Q),                         \tag{2}
\]
where $c(Q,P)$ counts saturated chains from $Q$ to $P$.

**Theorem 2.** Let $P\subset\mathbb R^n_+$ be a full-dimensional anti-blocking polytope, meaning $0\le y\le x\in P$ implies $y\in P$ coordinatewise. Normalize each coordinate maximum to 1. Then
\[
 D(P)=0\quad\Longleftrightarrow\quad
 P=\operatorname{STAB}(G)\quad\text{for a graph $G$ with no induced $P_4$ or $C_4$}.
 \tag{3}
\]
Here $\operatorname{STAB}(G)$ is the convex hull of incidence vectors of independent vertex sets. Such graphs are called trivially perfect. Their stable-set polytopes are faces of Hanner polytopes.

**Theorem 3.** For every $P$ as in Theorem 2, write $T(P)=\operatorname{conv}\{\pm(1,x):x\in P\}$. Then
\[
 D(T(P))=0\quad\Longleftrightarrow\quad P=\operatorname{STAB}(G)
 \quad\text{for a threshold graph $G$}.                           \tag{4}
\]
This includes all Hansen polytopes. The relation between threshold graphs and Hanner polytopes in the Hansen family was studied by [Freij, Henze, Schmitt and Ziegler](https://arxiv.org/abs/1201.5790). The implication from zero defect in the flag inequality is the question pursued here.

Neither the recursive argument nor the classifications use the recently posted [symmetric Mahler proof](https://github.com/openai/math/tree/main/preprints/The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026).

## 2. Proof of the facet recursion

Let $m_A(t)$ and $M_A(t)$ be the minimum and maximum of $\langle t,x\rangle$ on $A$. Write $w_A=M_A-m_A$ and $B_A=\{t:w_A(t)\le1\}$ in the parallel space of $A$. Then $B_A=(A-A)^\circ$. Choose a vertex $v(t)$ attaining $m_P(t)$ by a fixed tie-breaking order. The exceptional set of ties is null. The pyramid decomposition with common apex $v(t)$ gives
\[
 d|P|=\sum_F |F| h_F(v(t)),
\]
where $h_F$ is distance to the affine hull of $F$. This also holds when the apex lies on the boundary, since incident pyramids have zero volume. Integration over $B_P$ gives
\[
 d|P|\,|B_P|=\sum_F |F| J_F,\qquad
 J_F=\int_{B_P}h_F(v(t))\,dt.                                   \tag{5}
\]

Fix $F$, translate its affine hull through zero, and take its outward unit normal $\nu$. Write $t=y+s\nu$, $y\in\nu^\perp$. For fixed $y$ set
\[
 a=w_F(y),\qquad g(s)=m_F(y)-m_P(t),\qquad k(s)=M_P(t)-M_F(y).
\]
Both functions are nonnegative, convex, piecewise affine and Lipschitz. Since vertices of $P$ have nonpositive normal coordinates, $g$ is nondecreasing and $k$ nonincreasing. We have $w_P(t)=a+g(s)+k(s)$. For almost every $(y,s)$, $g'(s)=h_F(v(t))$. The width tends to infinity at either end of the line. Hence $I_y=\{s:w_P(y+s\nu)\le1\}$ is empty or a compact interval $[l,u]$. For a nonempty interval, including a singleton, the fundamental theorem of calculus gives
\[
 \int_{I_y}g'(s)\,ds=g(u)-g(l)=1-a-g(l)-k(u)\le 1-a.             \tag{6}
\]
The empty slice contributes zero. By Fubini and homogeneity of $w_F$,
\[
 J_F\le\int_{\nu^\perp}(1-w_F(y))_+\,dy
     =\int_0^1 r^{d-1}|B_F|\,dr=|B_F|/d.                       \tag{7}
\]
All integrands in (5) are bounded on compact sets. The last formula includes $d=1$ with counting volume on the zero space. Substitution in (5), followed by multiplication by $d((d-1)!)^2$, proves (1).

Suppose the extremal-pair condition holds. For any $y,s$, it is impossible that $g(s)$ and $k(s)$ are both positive. Otherwise strict separation persists under perturbation to a generic functional. The zero sets of $g$ and $k$ are closed opposite rays, both nonempty since sufficiently large normal tilts force one extremum onto $F$. They thus intersect at some $s_0$. If $a<1$, then $s_0\in I_y$, $g(l)=k(u)=0$ and (6) is sharp. The fibre bound is automatically sharp for $a\ge1$.

Conversely, a failure gives $y,s_0$ with $c=\min(g(s_0),k(s_0))>0$. By monotonicity $w_P(y+s\nu)\ge a+c$ for every $s$. Choose $\lambda>0$ with $\lambda a<1<\lambda(a+c)$. Thus $I_{\lambda y}$ is empty but the upper bound in (7) has positive integrand at $\lambda y$. This remains true on a neighborhood, using the same strict inequalities for $w_F$ and the two gaps evaluated at the fixed normal coordinate $\lambda s_0$. Hence (7) and (1) are strict.

Finally,
\[
 D(P)=\sum_F D(F)+\left(\sum_F W(F)-W(P)\right).                 \tag{8}
\]
Induction from a point gives nonnegativity, the hereditary equality condition and (2). In particular one obstructing face forces strict inequality in every polytope containing it as a face.

## 3. Two-level fibres and closure operations

Suppose the vertices outside a facet $F$ lie in a parallel hyperplane, with convex hull $B$. Identify the two parallel spaces by translation. For fixed $y$ let $a=w_F(y)$ and $b=w_B(y)$. Set the minimum on $F$ to zero by subtracting a constant, then write the minimum on $B$ as $-t$. The resulting coordinate change absorbs the positive layer height in (5). The weight is the indicator of $t>0$ up to a null set, and the width is $\max(a,b-t)+\max(0,t)$. Thus
\[
 J_F=\int_{\nu^\perp} (1-w_F(y))_+\,\mathbf 1_{\{w_B(y)\le1\}}\,dy. \tag{9}
\]
The contribution of $F$ is sharp precisely if $w_B\le w_F$ everywhere, equivalently $B-B\subseteq F-F$. Indeed $w_B(y)>w_F(y)$ allows rescaling and perturbing to obtain $w_F<1<w_B$ on an open set.

Call a polytope sharp when $D=0$. Products and joins of sharp polytopes are sharp. For products, faces are products, facets come from one factor, and extrema project to extrema on both factors. For a join $A*B$, each facet is $A'*B$ or $A*B'$ with a facet in one factor, allowing the empty face as facet of a point. If the two extrema come from different factors they cover all facets. If they lie in a single factor, they are its two extrema and cover that factor's facets. Apply this reasoning to every face of the join. In particular pyramids preserve sharpness.

A centrally symmetric free sum of two sharp centrally symmetric polytopes is also sharp. Its proper faces are joins of proper faces of the factors, allowing one empty component. The top-level condition follows because the two extrema of a generic functional are opposite vertices in one factor and cover that factor's facets, while every facet of the sum is the join of two facets. Consequently every Hanner polytope, built from segments by products and free sums, and every face of one, is sharp.

## 4. Anti-blocking polytopes

Use $P_4$ with edges $12,23,34$ and $C_4$ with the extra edge $41$. In each stable-set polytope $x_2+x_3=1$ defines a facet. It contains the affinely independent points $e_2,e_3,e_2+e_4,e_1+e_3$. For the path, the objective
\[
 x_1+x_4+(x_2+x_3)/2
\]
has values in $[1/2,3/2]$ on the facet, while $0$ and $e_1+e_4$ have values $0$ and $2$. For the cycle, the objective
\[
 x_1-x_4+(x_2-x_3)/2
\]
has values in $[-1/2,1/2]$ on the facet, while $e_4,e_1$ have values $-1,1$. Each strict separation survives perturbation, so neither polytope is sharp. For every graph $G$ and vertex subset $S$, $\operatorname{STAB}(G[S])$ is a coordinate face of $\operatorname{STAB}(G)$. Thus a sharp stable-set polytope forbids both induced graphs.

We record two elementary graph facts. If a graph has neither obstruction, the closed neighborhoods of adjacent vertices are nested. Otherwise one private neighbor from each side completes a path or cycle on four vertices. In a connected such graph a maximum-degree vertex is universal, since each neighbor's closed neighborhood is contained in its own. It follows by induction that these graphs are built by disjoint union and adjoining universal vertices. Their stable-set polytopes are constructed by products and pyramids, hence sharp. The same recursion proves that nonnegativity and the clique inequalities $\sum_{i\in C}x_i\le1$ describe the stable-set polytope. For a universal vertex $v$ one uses $x_{-v}/(1-x_v)$ if $x_v<1$, and $x=e_v$ otherwise. These polytopes are faces of Hanner polytopes, since products preserve the property, and a pyramid over a proper face is realized by joining it with an endpoint in a free sum with a segment. A whole Hanner polytope can first be made a proper face by taking its product with a segment.

We now prove necessity in (3) by induction. Dimension one is immediate. In dimension two, a sharp polygon has at most four sides because two vertices cover at most four edges. In a sharp quadrilateral, every generic antipodal pair must be opposite in cyclic order. Consequently the normal cone of each vertex is the negative of the normal cone of its opposite, by taking closures of the generic directions. Opposite edges are parallel, so the quadrilateral is a parallelogram. A normalized anti-blocking polygon of these types is the unit square or the coordinate simplex.

Let $n\ge3$. Every proper coordinate projection is identified with a face by setting the other coordinates to zero, by downward closure. Define a graph $G$ by $ij\in E(G)$ precisely when $e_i+e_j\notin P$. By induction every proper projection on $S$ equals $\operatorname{STAB}(G[S])$, since permitted pairs determine the graph. In particular every edge enforces $x_i+x_j\le1$ throughout $P$.

* If $G$ is empty, all proper cube corners belong to $P$. Each $x_i=1$ is a facet because it contains $e_i$ and $e_i+e_j$ for $j\ne i$. A generic functional with positive coefficients has its minimum at $0$, hence its maximum belongs to all these facets. Thus the all-ones vertex lies in $P$, giving the cube.
* If $G$ is complete, the functional $x_i+\sum_{j\ne i}x_j/(2(n-1))$ has unique maximum at $e_i$ by the pair inequalities, and unique minimum at $0$. A small generic perturbation preserves these extrema. Every facet missing $0$ must contain every $e_i$, hence is supported by $\sum_i x_i=1$. At least one such facet exists by boundedness. This gives the coordinate simplex.
* Otherwise, $G$ has an edge and all its cliques are proper. Every independent set has proper support and its incidence vector lies in $P$, so $\operatorname{STAB}(G)\subseteq P$. Every clique inequality holds in $P$ by projection. No obstruction can occur on a proper vertex subset. If there is no obstruction anywhere, the clique description just proved gives equality. In the only other case $G$ itself is $P_4$ or $C_4$. Both are bipartite and their edge inequalities and box bounds describe their stable-set polytopes. Indeed, for $t$ uniform on $[0,1]$, select vertices with $t<x_i$ in one part and $t>1-x_i$ in the other. The selected set is independent and its mean incidence vector is $x$. Thus again $P=\operatorname{STAB}(G)$, contradicting the explicit witnesses above.

This completes Theorem 2.

## 5. Twisted prisms

For any normalized anti-blocking $P$ let $A(P)=\{u\ge0:\langle u,x\rangle\le1\ (x\in P)\}$. Then
\[
 T(P)^\circ=\operatorname{conv}\{\pm(1,-2u):u\in A(P)\}.           \tag{10}
\]
Indeed a polar point $(s,z)$ must satisfy $|s+z\cdot x|\le1$ for all $x\in P$. Downward closure gives $|s|\le1$, $z_+\cdot x\le1-s$ and $z_-\cdot x\le1+s$. This gives the decomposition with coefficients $(1+s)/2,(1-s)/2$ and corresponding vectors $(1,-2z_-/(1+s))$ and $(-1,2z_+/(1-s))$. At a zero coefficient the relevant part of $z$ vanishes and that term is omitted. The reverse inclusion follows by testing the displayed generators.

Sharpness is invariant under polarity for centrally symmetric polytopes, by the formula for $W$ and reversal of flags. Since $P$ is a facet of $T(P)$, sharpness forces $P=\operatorname{STAB}(G)$ with $G$ trivially perfect. Equation (10) shows that $A(P)$ is sharp too. Its graph in Theorem 2 is the complement of $G$, since $e_i+e_j\in A(P)$ precisely when $ij$ is an edge of $G$. Thus $G$ also forbids induced $2K_2$. Such a graph is threshold. Indeed a connected graph without the three obstructions has a universal vertex by Section 4, while a disconnected one has an isolated vertex since at most one component can contain an edge. Delete that vertex and repeat.

Conversely, adding an isolated vertex replaces the twisted prism by a product with a segment up to a linear shear: the last coordinate $u$ becomes $2u-s$, where $s=\pm1$ on the two layers. Adding a universal vertex takes the free sum with a segment, since the two new vertices are opposites outside the old span. Starting from a segment proves (4).

## 6. Explicit quantitative obstruction

Write $N_H(G)$ for the number of vertex subsets inducing $H$. For $n\ge4$,
\[
 D(\operatorname{STAB}(G))\ \ge\ (n-4)!\big(4N_{P_4}(G)+8N_{C_4}(G)\big). \tag{11}
\]
Every order of deleting the $n-4$ complementary coordinates gives a distinct saturated chain to the corresponding coordinate face. It remains to verify the two local deficits.

For a graph $H$ on $k$ vertices write $v(H)=k!|\operatorname{STAB}(H)|$. If $H=P_4,C_4$, each induced graph is bipartite. Its anti-blocker is the stable-set polytope of its complement: the original stable-set polytope has inequalities with nonnegative upper normals given by the clique vectors, so its anti-blocker is their downward convex hull, by separation. Decompose the polar of the difference body by the positive coordinate set $S$ of its argument. On that orthant the width is the sum of support functions on $S$ and $S^c$ applied to absolute values. Integrating their sublevel volumes, which scale as the respective dimension powers, gives
\[
 4!\,|(\operatorname{STAB}(H)-\operatorname{STAB}(H))^\circ|
 =\sum_{S\subseteq[4]} v(\overline{H[S]})v(\overline{H[S^c]}).
\]
The beta integral for dimensions $k$ and $4-k$ gives the factor $k!(4-k)!/4!$ before normalization, including the empty-part cases by inspection.

| $H$ | $v(H)$ | sum for $\#S=0,4$ | sum for $\#S=1,3$ | sum for $\#S=2$ | $W$ | flags | $D$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $P_4$ | 5 | 10 | 20 | 14 | 220 | 224 | 4 |
| $C_4$ | 4 | 12 | 24 | 18 | 216 | 224 | 8 |

For reproducibility, integrating $(1-x_2)(1-x_3)$ over $x_2+x_3\le1$ in the positive quadrant gives $5/24$ for the path, and integrating $(1-\max(x_1,x_3))^2$ over the unit square gives $1/6$ for the cycle. Their complements are $P_4$ and $2K_2$ with normalized volumes 5 and 6. The three-vertex normalized volumes of $P_3$ and $K_2\sqcup K_1$ are 2 and 3, and the two-vertex values on an edge and a nonedge are 1 and 2. For flags, each three-dimensional facet contributes four times its edge count. The four coordinate facets of $P_4$ have edge counts $8,9,9,8$, and its three edge facets have $8,6,8$. For $C_4$ the four coordinate facets have 8 each, and its four edge facets have 6 each. These counts also follow by intersecting the explicit coordinate and edge inequalities. This proves (11).

## 7. Verification and remaining questions

The accompanying Lean file verifies the real one-dimensional normal integral identity, its upper bound and equality under a common zero, the missing-radius criterion, the full integral inequality and equality criterion for finite families of normal profiles under the explicit hypotheses of Profile, the two-level integral and its all-scale criterion, both four-variable separating objectives, and the abstract finite recursion and deficit propagation. The recursion takes the geometric one-step bound as an explicit hypothesis. The polytope-to-fibre reduction, Fubini in (5)–(7), the graph classifications and the volume computations in Section 6 are mathematical arguments in this text. They have not been machine checked end to end.

A second Lean file, **MahlerGraph.lean**, proves the graph decomposition, the threshold criterion in terms of all induced subgraphs, and the equality of the clique polytope with the actual convex hull of stable-set indicators for graphs without induced $P_4,C_4$. Its theorem **MakaiGraph.Graph.anti_blocking** takes a normalized downward-closed convex subset of a finite coordinate space and two geometric tests. It constructs the forbidden-subgraph-free graph directly from the missing corners and proves that the original set is its stable-set polytope. The two tests follow on paper from hereditary sharpness as follows.

* **Roof** describes each coordinate face by finitely many non-coordinate facet inequalities, with right-hand side one, in addition to nonnegativity and the vanishing of the unused coordinates. A facet through the origin of a full-dimensional anti-blocking set is a coordinate facet because the set contains every axis unit vector. Each coordinate attains its maximum at a point saturating every non-coordinate facet. Indeed perturb that coordinate objective to a generic positive objective, sufficiently slightly to preserve attainment of the original maximum among the finitely many vertices. The minimum is the origin, so the extremal-pair condition forces saturation.
* **FourTest** uses the coordinate face on any four specified indices. For an edge inequality supported on the middle pair with the four affinely independent equality points listed in Section 4, the extremal-pair condition on that coordinate face forces the facet to meet one of the two extreme level sets of any objective. Passage from generic objectives follows by continuity of support functions. In particular it gives a value at least the first endpoint unit vector's value or at most the last endpoint unit vector's value. The cycle objective in Section 4 violates this necessary condition on either forbidden configuration.

The Lean proof uses these two tests in place of the polygon base case and the bipartite rounding shortcut in the prose proof. Deriving the tests from the volume identities and combining all components in a single formal theorem remains to be done.
The hereditary condition gives a finite decision procedure for rational polytopes: for each face and one of its facets, try each ordered pair of vertices outside the facet and ask for a functional whose values at those vertices strictly bracket all values on the facet. These are finite linear feasibility problems, since homogeneous strict gaps can be scaled to 1. Classifying all polytopes that pass these tests remains open in this approach. Neither the full equality conjecture nor Kalai's $3^d$ face conjecture is inferred from the results above.



