# Structural consequences for the nonsymmetric equality problem

This note supplements **Hanner.md** and **mahler.md**. Here a polytope $P$ is *sharp* if $W(P)=\mathcal F(P)$ in the notation of the companion paper. The only input needed below is the hereditary extremal-pair property proved there, followed by the central classification of **Hanner.md** and the anti-blocking classification of **mahler.md**.

## 1. One pair can force central symmetry

**Proposition 1.** Suppose $P$ is sharp and contains two distinct vertices $u,v$ contained in no common proper face. Then $P$ is centrally symmetric, hence a Hanner polytope up to affine equivalence.

**Proof.** For a vertex $v$, write $N(v)$ for its closed cone of maximizing linear functionals. Take a generic objective maximized at $v$. Every facet through $u$ misses $v$, so must contain the minimizing vertex. Their intersection is $\{u\}$. Thus the minimizing vertex is $u$. Taking closures gives $N(v)\subseteq -N(u)$, and the roles of $u,v$ can be interchanged. Hence $N(v)=-N(u)$. Every facet contains one of $u,v$, since they are realized as the two extreme vertices of a generic functional. The extreme rays of the normal cone at a vertex correspond to its incident facets. Negation consequently pairs *all* facets of $P$ with parallel opposite facets.

For any generic objective with extreme vertices $p,q$, these vertices must cover both members of each pair of parallel opposite facets. As the members are disjoint, they contain one vertex each. Consequently $(p+q)/2$ lies in every middle hyperplane of every such pair. These hyperplanes have at most one common point, since the facet normals span the dual space by boundedness. They have one by using $u,v$. Every vertex maximizes some generic objective, so reflection through this common midpoint permutes the vertices. This proves central symmetry. $\square$

**Corollary 2.** In a sharp polytope the smallest face containing any two distinct vertices is a Hanner polytope, with those vertices opposite in that face.

Indeed sharpness passes to the smallest face and the two vertices have no common proper face there. In particular any nonsymmetric sharp polytope has every two vertices in a common proper face. This last condition alone is much weaker than sharpness. For instance a pentagonal pyramid has two base vertices in the base, and the apex shares a side face with each base vertex. The base pentagon cannot be sharp because no two vertices cover all five sides.

## 2. Classification in the presence of a simple vertex

**Theorem 3.** Every positive-dimensional sharp polytope having a simple vertex is an affine image of $\operatorname{STAB}(G)$ for a trivially perfect graph $G$. Conversely those stable-set polytopes are sharp and have a simple vertex.

**Proof.** Translate the simple vertex to zero and take its incident edge endpoints as the standard unit vectors. Then $P$ lies in the nonnegative orthant, and its facets through zero are exactly the coordinate facets. We claim that $P$ is anti-blocking, by induction on the dimension. This is immediate for an interval.

If a vertex has all coordinates positive, it shares no proper face with zero. Proposition 1 makes $P$ centrally symmetric with all facets occurring in parallel pairs. Every facet must then contain zero or its antipode, because any generic functional maximized at zero is minimized at its antipode. Thus there are exactly $d$ pairs of facets. In the given coordinates these bound a box, and the prescribed edge endpoints make this box $[0,1]^d$.

Otherwise every vertex is in a coordinate facet. Each such facet is sharp and has zero as a simple vertex. In the remaining coordinates its incident edge endpoints are still the unit vectors. Each is therefore anti-blocking by induction. Their convex hull is anti-blocking as well. Explicitly, write $x=\sum_i t_i x_i$ with $x_i$ in these facets. If $0\le y\le x$, multiply every $x_i$ by the same diagonal contraction whose $j$th entry is $y_j/x_j$ when $x_j>0$ and zero otherwise. The resulting points belong to the same facets and average to $y$. The convex hull equals $P$ since it contains every vertex. The anti-blocking property and the edge endpoints force the coordinate maxima to be one. Apply Theorem 2 of the companion.

Conversely the origin in every stable-set polytope is simple: the polytope lies in the orthant and contains zero and all coordinate unit points. The graph class in the theorem gives sharpness by the product and pyramid closure. $\square$

## 3. What the two reductions leave open

The remaining case of [Winter's Conjecture 3(ii)](https://arxiv.org/pdf/2610.09990) consists of nonsymmetric polytopes without simple vertices, where all vertex pairs are cofacial. This is a real gap in the classification. For example the product of a triangle and a three-dimensional cross-polytope is sharp, is nonsymmetric, and every vertex has degree $2+4=6$ in dimension five. It has no simple vertex. It is a face of a Hanner polytope and is not a counterexample. The example precludes trying to complete the proof by claiming every sharp polytope is centrally symmetric or has a simple vertex.

There are further elementary reductions. Any smallest-dimensional counterexample must have all proper faces affinely equivalent to faces of Hanner polytopes. It cannot be a nontrivial product or join, since the factors occur as faces, and the class of faces of Hanner polytopes is closed under products and joins. To see closure under joins, first make each factor a proper face of a Hanner polytope by taking a product with a segment if necessary, then take their free sum in complementary subspaces. No assertion that every remaining polytope has such a decomposition is made here.

The propositions in this note have been proved in prose. They are separate from the formal implications in the three Lean files.
