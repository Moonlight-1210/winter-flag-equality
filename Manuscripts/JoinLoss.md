# Where the first failure of extension occurs

Fix a nonempty two-level polytope $P$. Write faces as vertex sets when using incidence. Call a cover $F\prec Q$ blocked if two normalized global facet slacks $r,s$ satisfy
$$
  r+s\le 1\quad\text{on }F,\qquad
  (r,s)(x)=(1,1),\quad (r,s)(y)=(0,0)
  \quad\text{for some }x,y\in Q\setminus F.
$$
This is exactly [condition (I)](Incidence.md). A face is called sharp if it has the bounded affine extension property on every nonempty face.

**Theorem.** If $P$ is not sharp, choose $Q$ inclusion-minimal among the upper faces of blocked covers. Every nonempty proper face of $Q$ is affinely equivalent to a Hanner face. For **every** blocked cover $F\prec Q$, the lower face $F$ is a join of two nonempty Hanner faces, is not centrally symmetric and is not a nontrivial Cartesian product. Conversely a single blocked cover of this kind disproves sharpness. Consequently, on two-level polytopes, testing (I) just on covers whose lower face is a join of Hanner faces suffices.

This test retains all possible upper faces. It is not a bound on how many layers of the face lattice one must explore.

## From incidence to minimality

If a proper face $G$ of $Q$ were not sharp, the incidence theorem applied to $G$ would yield a blocked cover in $G$. Each facet of $G$ is the trace of an ambient facet. The binary normalized slack restricts exactly to the required slack. This gives a blocked cover in $P$ whose upper face lies in $G$, a contradiction. Apply the [classification](../Lean/WinterClassification.lean) to each such proper face. Conversely, a blocked cover prevents extension of $(r+s)|_F$ since its every affine extension has values differing by two at $x,y$.

## Central symmetry

Both rows vary on $F$. Indeed an affine function constant on $F$ is constant on the opposite level of $Q$, whereas both rows increase by one from $y$ to $x$. If $F$ were centrally symmetric, each nonconstant binary row would be $1/2$ at its center. Thus $r+s$ would attain its maximum one there, forcing constancy on $F$ and hence on the opposite level. This argument requires no minimality.

## Descent through a product

Assume that $F=U\times V$ in affine coordinates, where both factors have positive dimension. Complete these coordinates with a height $t$ to an affine chart of $Q$, with $F$ at height zero and all remaining vertices at height one. A binary affine function on $F$ varies in at most one factor. If it varied in both, choose a pair of vertices in each factor with strictly increasing values. The sum of the two increases would be two on the resulting rectangle. Since the positive supports of $r,s$ on $F$ are nonempty and disjoint, the two rows vary in the same factor, say $U$.

Every normalized facet slack of $Q$ is binary on $F$, so in this chart it depends on $t$ and at most one of $U,V$. The simultaneous inequalities at any fixed height therefore give a Cartesian product in these coordinates. In particular at height one the two coordinates of any two vertices can be recombined into another vertex. This uses two-levelness of $Q$, without an assumption of bounded extension on $Q$.

Choose a facet $J$ of $V$. The ridge $T=U\times J$ of $Q$ lies in a second facet $G$. Its slack is zero on $T$ and varies only in the second factor and height. Choose a vertex $w\in G\setminus F$. At height one replace the second coordinates of $x,y$ by that of $w$. The resulting two vertices lie in $G\setminus T$, and $r,s$ keep their original values. Thus $T\prec G$ is blocked by the same two global rows. This contradicts minimality.

A nonempty Hanner face is centrally symmetric, a nontrivial product, or a join of two nonempty Hanner faces, by the recursive structure theorem. The first two alternatives have just been excluded. More generally, even outside that trichotomy, a product decomposition of a lower face always allows descent of a blocked cover by one dimension.

## Formal statements and scope

[WinterTopSplice](../Lean/WinterTopSplice.lean) proves recombination in affine evaluation coordinates. The functional $u|_F\mapsto u(x)-u(y)$ is well-defined by equal heights. Composing with the pullback of the projection to one factor and adding evaluation at $y$ gives the mixed point. The two-level realization theorem turns it into a vertex. [WinterProductLoss](../Lean/WinterProductLoss.lean) proves descent and [WinterProductVertices](../Lean/WinterProductVertices.lean) supplies the product chart from an actual geometric decomposition. [WinterMinimalLoss](../Lean/WinterMinimalLoss.lean) treats minimality, central symmetry and the Hanner trichotomy. [WinterJoinLoss](../Lean/WinterJoinLoss.lean) gives the resulting tests for actual finite hulls and the flag equality. The formal predicate includes the stronger conditions on all proper faces of the upper face.

Product structure of binary slack matrices has a substantial literature, including [Aprile et al.](https://arxiv.org/abs/2106.12829). The distinction to investigate in priority searches is the descent of the *same pair* of obstructing rows to a proper cover. No claim of a complete list of minimal obstructions is made.
