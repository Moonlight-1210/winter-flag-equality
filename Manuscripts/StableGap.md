# The least positive flag defect of a stable-set polytope

Research draft, 15 December 2026. The proof uses the one-step inequality of [mahler.md, Theorem 1](mahler.md). It is independent of the proposed classification of all equality cases. Section 4 computes the extremal family's two volumes directly. The constructions by wedges are classical. Priority for the defect theorem and its applications has not been established.

## 1. Statement

Let $G$ be a simple graph on $n$ vertices. Write $P_G$ for the convex hull of the indicator vectors of its independent sets. Let $\mathcal F$ count maximal chains of nonempty faces. For any $d$-polytope $P$ write
\[
 W(P)=(d!)^2 |P|\,|(P-P)^\circ|,\qquad D(P)=\mathcal F(P)-W(P)
\]
in intrinsic coordinates. These quantities are invariant under affine equivalence. Call a polytope sharp when $D=0$.

**Theorem.** If $n\ge4$ and $P_G$ is not sharp, then
\[
 D(P_G)\ \ge\ 4(n-3)!.
\]
Equality holds precisely when $G$ consists of a clique on $n-2$ vertices with two additional leaves attached to distinct clique vertices. No perfection assumption is required.

The extremal examples $K_m$ have $n=m+4$ and fail the extremal-pair condition for the first time at codimension $m$. Thus even among stable-set polytopes, checking that condition down to a fixed codimension cannot suffice in arbitrary dimension.

We use the following inputs from [mahler.md](mahler.md). The defect is nonnegative and satisfies
\[
 D(P)=\sum_{F\text{ facet}}D(F)+\Delta(P),\qquad
 \Delta(P)=\sum_{F\text{ facet}}W(F)-W(P)\ge0.
\]
The last term vanishes iff each facet contains at least one extreme vertex of every generic objective. A strict bracketing of every value on one facet by two values on the polytope therefore gives $\Delta(P)>0$. Products and pyramids of sharp polytopes are sharp. The starting values are $D(P_{P_4})=4$, $D(P_{C_4})=8$, computed in §6 of that note. The inequality studied here is [Winter's flag bound](https://arxiv.org/abs/2610.09990).

## 2. Facets and reductions

Call a four-set bad if it induces a chordless path $P_4$ or a chordless cycle $C_4$. A graph with no bad set has sharp stable-set polytope. Indeed the closed neighborhoods of the endpoints of each edge are nested, since two private neighbors would yield a bad set. In a connected graph a maximum-degree vertex is then universal, by propagation along paths. Disjoint union gives a product and adjoining a universal vertex gives a pyramid. Conversely a bad set gives a nonsharp face by setting outside coordinates to zero.

Each $x_b=0$ is a facet affinely equivalent to $P_{G-b}$, since it contains zero and the other coordinate vectors. A second copy occurs when $b$ is simplicial, meaning its neighbors form a clique. The clique inequality on $N[b]$, the closed neighborhood of $b$, defines the facet
\[
 x_b=1-\sum_{i\in N(b)}x_i.
\]
Indeed every independent set of $G-b$ has a unique completion satisfying this equation, obtained by inserting $b$ precisely when no neighbor is selected. Projection and the displayed affine map are inverse on the two polytopes. Different closed neighborhoods yield different facets, all missing zero.

More generally any maximal clique $C$ gives a facet $\sum_{i\in C}x_i=1$. The points $e_i$ for $i\in C$ and $e_j+e_{i(j)}$ for $j\notin C$, with $i(j)\in C$ nonadjacent to $j$, are $n$ affinely independent points on it.

**Lemma.** In a graph without induced $C_4$, if a maximal clique $C$ contains no vertex $b$ with $N[b]=C$, then $\Delta(P_G)>0$.

For vertices outside $C$, choose one representative for each distinct inclusion-maximal nonempty neighborhood in $C$. These representatives form an independent set $S$. Indeed if two were adjacent, incomparable neighborhoods and two witnesses in $C$ would form an induced $C_4$. Every member of $C$ has a neighbor in $S$. On the clique facet,
\[
 \tfrac12\le \sum_{j\in S} x_j+\tfrac12\sum_{i\in C}x_i\le |S|-\tfrac12,
\]
since any stable set meeting $C$ must omit at least one member of $S$. The empty set and $S$ give $0$ and $|S|$, proving the lemma. Conversely if every maximal clique has such a vertex and clique and coordinate inequalities suffice, each clique facet has an affine retraction from the polytope by the completion formula, so $\Delta=0$. Only the strict implication will be needed.

For polytopes of dimensions $a,b$ we will also use
\[
 \mathcal F(A\times B)=\binom{a+b}{a}\mathcal F(A)\mathcal F(B),
 \qquad W(A\times B)=\binom{a+b}{a}W(A)W(B).
\]
Flags interleave, and widths add. Integrating the sum-of-widths sublevel set gives the volume factor $a!b!/(a+b)!$ by the beta integral. For a pyramid $Q$ of dimension $n$ over $A$, both quantities multiply by $n+1$. For flags insert the apex into the ordered face chain of the base, allowing insertion before the first face or after the last. For $W$, choose height 1 and apex above zero. Above a dual base direction $y$ with $w_A(y)\le1$, the permissible apex values have interval length $2-w_A(y)$. The mean of $w_A$ over its unit ball is $(n-1)/n$ by homogeneity. Thus the polar volume multiplies by $(n+1)/n$, while primal volume multiplies by $1/n$.

## 3. Proof of the bound and necessity in equality

Induct on $n$, starting with the two bad four-sets. If $G$ is disconnected, let a component of order $a$ contain a bad set, and let $b=n-a>0$. Using nonnegativity and $\mathcal F(B)\ge(b+1)!$ gives
\[
 D(P_G)\ge \binom{n}{a}4(a-3)!(b+1)!>4(n-3)!.
\]
The elementary flag bound here follows by induction since a $b$-polytope has at least $b+1$ facets. A universal vertex cannot occur in a bad set, and deleting it gives the base of a pyramid. Then $D(P_G)\ge(n+1)4(n-4)!>4(n-3)!$. Assume henceforth $G$ is connected without a universal vertex, and $n\ge5$.

**At least two bad sets.** Their common intersection $J$ has at most three vertices. Deleting any vertex outside $J$ preserves some bad set. Hence at least $n-3$ distinct coordinate facets each contribute at least $4(n-4)!$, proving the bound.

Equality would force $|J|=3$ and each such deletion to leave exactly one bad set, a $P_4$, by the inductive equality description. Indeed the claimed extremal graphs have precisely one bad set, since an induced path of length three must use both leaves and their two neighbors, and there is no induced $C_4$. Each bad set now consists of $J$ and a single additional vertex. Deleting any vertex outside $J$ removes at most one bad set. Thus there are exactly two bad sets, every outside vertex belongs to one of them, and $n=5$. Both are paths. Fix one path $u,v,t,w$ in order, and a maximal clique $C$ containing $v,t$. Neither middle vertex has closed neighborhood $C$. Any other such vertex must be the fifth vertex and must miss $u,w$ by the clique property. This would be the claimed extremal graph on five vertices, which has only one bad set. The lemma gives $\Delta>0$, excluding equality.

**A unique bad set $H$.** The outside vertices can be partitioned into $A$, seeing none of $H$, $C$, seeing all of it, and, only for a path $u,v,t,w$ in order, $B$, seeing precisely $v,t$. To check this, a single neighbor extends an induced three-vertex path starting with that neighbor. For a cycle, two opposite neighbors give a second cycle, two consecutive ones extend to an induced path, and three neighbors give a cycle using the omitted vertex. For a path, a neighbor pair at distance two gives a cycle and the two endpoints give a path with either adjacent inner vertex. The pair $u,v$ gives a path through $v,t,w$, and symmetrically for $t,w$. Three neighbors omitting an inner vertex give a cycle and three omitting an endpoint give a path starting at that endpoint and passing through its neighbor, the new vertex and the far endpoint.

The set $C$ is a clique, since two nonadjacent members and two nonadjacent points of $H$ give a cycle. There is no edge $ab$ between $A,B$, because $a,b,v,u$ would be a path. All edges between $C,B$ occur, since otherwise $u,c,t,b$ is a path. If $C$ is nonempty and $A$ empty, any member of $C$ is universal. If both are nonempty, every component of $G[A]$ must touch $C$. The induced graph on $A\cup C\cup\{u\}$, using any fixed vertex of $H$ for a cycle, is connected and has no bad set. Its universal vertex belongs to $C$ and is universal in $G$, again impossible. Consequently $C$ is empty and connectedness forces $A$ empty.

We are left with a path and a nonempty set $B$. The induced graph on $B$ has no bad set. Such a graph has a simplicial vertex, and if incomplete it has two simplicial vertices with different closed neighborhoods. This follows by induction, taking vertices in distinct components when disconnected and removing a universal vertex otherwise. In the connected incomplete case deletion leaves an incomplete graph, and adding the universal vertex back preserves both simpliciality and the distinction. These vertices remain simplicial in $G$ since each acquires the same two adjacent neighbors $v,t$.

The $n-4$ deletions in $B$ retain the path. At least one additional, noncoordinate facet contributes the same lower bound $4(n-4)!$ by simplicial completion. This proves the theorem's lower bound. If $B$ is incomplete there are at least two additional facets and the bound is strict. A complete $B$ gives precisely the claimed extremal graph.

## 4. Direct computation on the extremal family

Write $m=n-4\ge0$, $r=m+3$, and let $K_m$ denote the polytope in the theorem. The two middle vertices are $v,t$, the leaves are $u,w$, and the remaining clique coordinates are $s_1,\ldots,s_m$. We use the redundant variable $s_0=1-v-t-\sum_{i=1}^m s_i$. The description is
\[
 u,v,t,w,s_0,\ldots,s_m\ge0,\qquad
 v+t+\sum_{i=0}^m s_i=1,\qquad u+v\le1,\quad w+t\le1 .
\]
Volumes in this section omit $s_0$. For the description, select a central vertex or none with probabilities $v,t,s_1,\ldots,s_m,s_0$. Select each leaf conditionally when its neighbor is absent to realize its prescribed marginal, using zero when the conditioning event has probability zero. This gives all the indicated points as convex combinations of stable sets.

**Flags.** The $m+1$ facets $s_i=0$ are copies of $K_{m-1}$ for $m\ge1$, and the single such facet at $m=0$ is a tetrahedron. The facets $v=0,t=0$ are copies of $I\times\operatorname{pyr}(\Delta_m\times I)$. The four facets $u=0,u+v=1,w=0,w+t=1$ are copies of $\operatorname{pyr}(\Delta_{m+1}\times I)$. Here $I$ is an interval and $\Delta_j$ a $j$-simplex. For example at $v=0$ the coordinate $u$ is free, and in the remaining coordinates $t=1$ is an apex over the product at $t=0$. At $u=0$ drop $u$, again taking $t=1$ as apex. All listed facets have the asserted dimension and the description supplies all of them.

Writing $N_m=\mathcal F(K_m)/(m+1)!$ and $N_{-1}=24$, the product and pyramid formulas give
\[
 N_m-N_{m-1}=8\big[(m+3)^2(m+1)+(m+4)(m+2)^2\big].
\]
Direct subtraction gives $N_m=4(r^2-1)(r^2-2)$, including $N_0=224$.

**Primal volume.** Integrate $(1-v)(1-t)$ over the central $(m+2)$-simplex. The uniform averages of $v,t,vt$ are $1/r,1/r,1/[r(r+1)]$. Thus
\[
 n!\,|K_m|=r^2-r-1 .
\]

**Polar volume.** For an induced vertex subset $S$, let $A_S$ consist of the nonnegative weights of total weight at most one on each independent set of the induced graph. Write $a(S)=|S|!\,|A_S|$ with $a(\varnothing)=1$. On the orthant positive on $S$ and negative on its complement, the width is the sum of the two support functions on nonnegative weights, by downward closure. The beta integral gives
\[
 n!\,|(K_m-K_m)^\circ|=\sum_S a(S)a(S^c).
\]
The polytope $A_S$ is the convex hull of the central unit cube and the unit cubes on each surviving outer edge, including a segment for any isolated leaf. This follows by separation from the clique description already proved, also valid on each induced subgraph. In detail the hull of those cubes is downward closed. A point of the positive orthant outside it is strictly separated by a nonnegative vector, obtained by discarding negative coefficients. Scale the separator to maximum one on the cubes. It satisfies every clique inequality of the induced subgraph and strictly violates the alleged polar bound at the point.

Let $k$ count central vertices in $S$, and let $E(S)$ be the set of surviving outer edges. Then
\[
 a(S)=\sum_{U\subseteq E(S)}(k-|U|)!.
\]
Indeed the central cube contributes $k!$. Adding an isolated leaf is pyramiding, preserving normalized volume. For a leaf attached to coordinate $i$, the new hull is the convex hull of $P$ at height zero and $[0,e_i]$ at height one. If $p=\dim P\ge1$, Fubini on the parallel lines gives section volume
\[
 (1-z)^p |P|+z(1-z)^{p-1}|\pi_{\widehat i}P|.
\]
Integration and normalization add the normalized volume of the projection deleting $i$. This projection is exactly the earlier cube hull with $i$ removed. Because the two leaf neighbors differ, any previously counted edge remains available. This proves the expansion by induction.

In the orthant sum, mark any subset $U$ of the two outer edges. Each marked pair must lie on a single side. There are $2^{|U|}$ choices for those pairs and $2^{2-|U|}$ choices for unmarked leaves. If $h=m+2-|U|$ unmarked central vertices remain, their factorial sum over the two sides is $\sum_j\binom hj j!(h-j)!=(h+1)!$. Consequently
\[
 n!\,|(K_m-K_m)^\circ|
 =4\big[(m+3)!+2(m+2)!+(m+1)!\big]
 =4(m+1)!(r^2+r-1).
\]
Multiplying and subtracting gives the exact values
\[
 \boxed{D(K_m)=4(m+1)!},\qquad
 \frac{D(K_m)}{\mathcal F(K_m)}=\frac1{(r^2-1)(r^2-2)}.
\]
The relative formula is an example, with no assertion of relative optimality.

## 5. How late the obstruction can first appear

Each of the six facets outside the $s$-family is sharp. When $m\ge1$, the $m+1$ remaining facets have total defect $(m+1)D(K_{m-1})=D(K_m)$, giving $\Delta(K_m)=0$. Following a saturated chain, until a sharp face is reached the only transitions are $K_j\to K_{j-1}$. Hence every face of codimension less than $m$ has $\Delta=0$, including the whole body when $m>0$. At codimension $m$ there are precisely $m+1$ nonsharp faces, each retaining one $s_i$ and isomorphic to $K_0=P_{P_4}$. On $v+t=1$ in that face, $u+w+(v+t)/2$ lies in $[1/2,3/2]$, whereas its full range includes 0 and 2.

For $m=1$ take $t$ as height. The bottom is a square pyramid times a segment. The first projected factor with height is a pyramid over $\Delta_2\times I$ with apex $v=1$. Every mixed facet of this projected factor meets its bottom in a facet there, as seen directly by restricting $u=0$, $u+v=1$, $s_0=0$, $s_1=0$, or $v=0$ to $t=0$. The second factor with height is a triangle. Nevertheless the mixed subface $s_1=0$ of the full body fails the extremal-pair condition. This tests the need for mixed subfaces in the proof of Lemma 1 of [WinterComplete.md](WinterComplete.md).

## 6. Arbitrary polytopes as faces below an arbitrarily long sequence of equalities

These constructions fit the [generalized wedge and wedge product of Rörig and Ziegler, Definitions 2.1 and 2.8](https://arxiv.org/pdf/0908.3159). The family $K_m$ splits just the central slack of $K_0$ into $m+1$ nonnegative summands, a generalized wedge with an $m$-simplex when $m\ge1$. The following observation uses all slacks.

**Proposition.** For any positive-dimensional polytope $P$ and integer $m\ge1$ there is a polytope $Q$ containing $P$ as a face such that each face of codimension less than $m$ has an affine retraction onto each of its facets. In particular $\Delta$ vanishes through those levels. If $P$ is two-level, $Q$ may also be taken two-level.

Take $f$ irredundant facet slacks $\sigma_i(x)$ in intrinsic coordinates and set
\[
 Q=\{(x,z): z_{ij}\ge0,\quad \sum_{j=0}^m z_{ij}=\sigma_i(x)\quad(1\le i\le f)\}.
\]
Projection gives $P$, and making only one coordinate per group available gives a face affinely equivalent to $P$. The dimension is $\dim P+mf$, using an interior point with all coordinates positive. Any face is specified by setting coordinates to zero. In a fixed group any $m$ zero equations are independent on the ambient affine space, since zero-sum variations in the group are free. Thus a face of codimension $<m$ retains at least two available coordinates in each group. Its facets each set one further coordinate to zero. Sending that coordinate's entire value into any other available coordinate of the same group gives a linear retraction. This preserves all earlier equations. For any linear objective its difference from the pullback by that retraction is a fixed multiple of the nonnegative deleted coordinate. According to its sign, the minimum or the maximum is attained on the facet. This proves $\Delta=0$.

At a vertex of $Q$, at most one coordinate per group can be positive, by opposite perturbations. The projected point must be a vertex of $P$, since within this choice of coordinates the corresponding face is a copy of $P$. Hence binary slacks on $P$ yield binary facet slacks on $Q$. This proves the proposition. For nonsharp $P$ it gives examples with $D(Q)>0$ by heredity, regardless of the number of preceding levels at equality.
