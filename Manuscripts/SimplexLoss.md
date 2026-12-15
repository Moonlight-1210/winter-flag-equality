# The first two losses of a simplex facet

*Paper proof. The incidence, column and restriction formulas used as inputs have Lean proofs. The distribution estimates below have not been formalized.*

For a simplex facet $F$ of a two-level $d$-polytope $Q$, put
$$
   \eta(F,Q)=1-\frac{|\rho_F E(Q)|}{|E(F)|}.
$$
Volumes are in the same affine-function coordinates on $F$. The number $\eta$ is the fraction of effects on $F$ that fail to extend to $Q$. This is a local quantity. The [defect identity](WinterRevision.md) says that this cover contributes exactly $d!\,\eta(F,Q)$ to the flag defect of $Q$ since $F$ is a simplex.

**Theorem.** The first two positive values of $\eta$ over all such covers, allowing every dimension, are $1/12$ and $2/15$. Both are attained. More precisely, take binary barycentric lifts as in the [column formula](Simultaneous.md). For each pair of vertices off $F$ take the difference of their columns, identify opposite vectors, and discard those with fewer than four nonzero coordinates. Call the resulting set $\mathcal D$.

* If $\mathcal D$ is empty, then $\eta=0$.
* If $\mathcal D$ consists of one vector with four nonzero coordinates, then $\eta=1/12$.
* Otherwise $\eta\ge2/15$. Equality holds precisely for two vectors, each with four nonzero coordinates, sharing three coordinates on which the signs agree after possibly negating one vector.

In particular, in the [minimal setting](FirstLinear.md), where the two optimal extension costs are the same integer $k$, every blocked simplex facet with $k\ge3$ has $\eta\ge29/180$. The bounds concern a single cover. They impose no uniform bound below one on the ratio $W(P)/\mathcal F(P)$ for arbitrary two-level polytopes.

## The slab computation

A uniform effect on $F$ gives independent uniform values $U_i$ on $[0,1]$ at its vertices. The available translations on the other layer show that extension fails exactly on the union of the events
$$
           |\langle a,U\rangle|>1,\qquad a\in\mathcal D .
$$
Indeed the columns have equal weight, so every difference has equally many plus and minus signs, and differences with at most two nonzero entries cannot contribute. Replace the $U_i$ by $X_i=U_i-1/2$. A vector with $2k$ nonzero coordinates contributes an event of probability
$$
    p_k=\Pr\{|X_1+\cdots+X_{2k}|>1\}
        =\frac{2}{(2k)!}\sum_{j=0}^{k-2}(-1)^j\binom{2k}{j}(k-1-j)^{2k}.
$$
The second equality follows from inclusion-exclusion on a simplex in the positive orthant clipped by the coordinate unit cube. In particular $p_2=1/12$ and $p_3=29/180>2/15$. The $p_k$ are nondecreasing. A sum of centered uniforms has an even density nonincreasing on the positive half-axis, by induction since convolution with a uniform averages over a translating interval. For such a density an interval of any given length has largest mass when centered. Conditioning on the extra two summands proves the assertion.

## Overlap of two four-coordinate events

Let $E_a,E_b$ be distinct events on four-coordinate supports. If the supports agree, the balanced signs differ in exactly two places up to orientation. Both $|\langle a+b,X\rangle|$ and $|\langle a-b,X\rangle|$ are at most two, so the two events are disjoint.

Suppose the supports overlap in $j\le3$ coordinates. Condition on these shared coordinates. The remaining coordinates are disjoint, giving conditional independence. Let $q_a,q_b$ be the two conditional probabilities. By Cauchy–Schwarz
$$
      \Pr(E_a\cap E_b)\le
      \sqrt{\mathbb E q_a^2\,\mathbb E q_b^2}.
$$
Both second moments depend only on $j$, by symmetry of the centered uniforms. They are nondecreasing in $j$ by conditional Jensen. The increase from two to three is strict because, on a positive measure set of two-coordinate sums near $1/2$, the conditional probability depends on the third coordinate. For three shared coordinates with signed sum $T$, the probability is $(|T|-1/2)_+$. On the interval $[1/2,3/2]$ the density of $T$ is $(3/2-t)^2/2$. Thus
$$
     \mathbb E q_a^2=\int_{1/2}^{3/2}(t-1/2)^2(3/2-t)^2\,dt=1/30.
$$
At $j=3$ equality in Cauchy–Schwarz holds exactly for aligned or opposite signs on the overlap. If the signs are mixed, take the shared variables close to their endpoints in the direction of the first vector. Its $q$ is close to one, whereas the second $q$ is close to zero. The union therefore has probability at least $2/12-1/30=2/15$, with equality as stated.

A third distinct four-coordinate direction strictly enlarges the union. For a direction $c$, set $X_i=(1/4+\varepsilon)c_i$ with $0<\varepsilon<1/12$. This lies in the interior of the centered cube, gives absolute value greater than one on $c$ and less than one on every other direction of size four, since the absolute inner products are at most three. The strict inequalities persist on a neighborhood. This also proves uniqueness of the first positive value's description.

## Realizations

Use a graph on $d$ vertices with at least one edge. Take the convex hull of $e_i$ and $-e_i-e_j$ for edges $ij$, in $\mathbb R^d$. These are all vertices. The first group forms the simplex facet $\sum z_i=1$ and the second group is a set of distinct vertices of a translated cube on $\sum z_i=-2$. The height is $t=(1-\sum z_i)/3$. The rows $r_i=z_i+t$ are binary barycentric lifts, so the zero sets of the top columns are the edges.

For the graphs below there are no isolated vertices. A nonnegative affine function is uniquely $\sum_i a_i z_i+b t$ with $a_i\ge0$ and $a_i+a_j\le b$ on every edge. A nonzero one has $b>0$. Thus the extreme rays are obtained by normalizing $b=1$ and taking the vertices of this system. For a single edge its feasible region is a triangle. For the two-edge path with central vertex $i$ it is a pyramid over the square at $a_i=0$ with apex $a_i=1$ and the other entries zero. Products describe disjoint unions. These feasible regions have binary vertices, and the resulting extreme slacks are binary on both layers. Every facet slack is on an extreme ray, proving two-levelness in the cases used.

Two disjoint edges give one four-coordinate direction, with loss $1/12$. The edges $12,13,45$ give exactly two such directions and these agree on three coordinates, giving $2/15$. Iterated pyramids preserve the local losses by adjoining the same apex to the facet and the upper polytope, so each example works in every higher dimension.

## Consequence for flags

Write $c(Q,P)$ for the number of saturated chains from $Q$ through $P$, including the trivial chain when $Q=P$. Summing the [defect recursion](WinterRevision.md) gives
$$
  \mathcal F(P)-W(P)
  \ \ge\sum_{\varnothing\ne Q\le P}c(Q,P)\,(\dim Q)!
        \sum_{\substack{F\prec Q\\F\ {\rm simplex}}}\eta(F,Q).
$$
Every term omitted is nonnegative. There is no overcount from nested failures, because the local defect at each step subtracts the separate defects of all the children. For a computable lower bound replace each positive $\eta$ by the appropriate value above. In the [local simplex class](SimplexStar.md), all facets are simplices and every nonsharp example has equal blocks with at least three vertices and at least two blocks. All facets then have a failing pair. The first-loss bound alone gives $\rho\le11/12$, and equality forces exactly two blocks of size three, recovering the sharp bound without computing any total volume.
