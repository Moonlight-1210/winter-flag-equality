# An incidence test and an extension gap

*Research note, 15 December 2026. The results through the local norm certificate are formalized in the modules linked below. The more general quantitative bounds have their own verification status.*

## The test

Write every face as its set of vertices. A polytope is two-level if each facet has a slack equal to zero on that facet and one on all the remaining vertices. For a nonempty face $Q$ of $P$, a facet $F$ of $Q$, and two facets $A,B$ of $P$, consider the three conditions

$$
 F\subseteq A\cup B,\qquad Q\setminus(F\cup A\cup B)\ne\varnothing,\qquad
 (Q\cap A\cap B)\setminus F\ne\varnothing. \tag{I}
$$

The union here is a union of vertex sets. In particular the first inclusion allows the two sets to cover different vertices of $F$.

**Theorem.** For any nonempty real polytope $P$ the following are equivalent.

* Every affine function on a nonempty face with values in $[0,1]$ extends affinely with values in $[0,1]$ on $P$.
* $P$ is two-level and no quadruple $(Q,F,A,B)$ satisfies (I).
* $P$ is affinely equivalent to a nonempty face of a Hanner polytope.
* $P$ attains equality in Winter's flag bound in its affine hull.

The first two assertions are equivalent by the argument below, independently of the volume and Hanner classifications. For the remaining equivalences use [WinterClassification](../Lean/WinterClassification.lean). The [Lean incidence theorems](../Lean/WinterIncidence.lean) for the actual flag expression use full-dimensional coordinates. When the vertex lists of faces and their cover relations are supplied one can simply check pairs of global facets for each cover. This statement allows the entire face lattice as input, which can have exponentially many elements.

## Derivation

Use the two facts proved in [WinterJoin](../Lean/WinterJoin.lean), [AffineEffects](../Lean/AffineEffects.lean) and [WinterEffectExtreme](../Lean/WinterEffectExtreme.lean). First, the extension property forces two-levelness. Second, on a polytope with that property the effects form the convex hull of those taking only zero and one on vertices. The second assertion follows by perturbing at an extreme effect and descending to a facet. A detailed argument appears in [the quantitative note](Quantitative.md).

Work now on an arbitrary two-level $P$. For any facet $J$ of a face $F$, choose a global facet containing $J$ and missing a vertex of $F$ outside $J$. This is possible since $J$ is the intersection of all the facets containing it. Maximality makes the trace on $F$ equal to $J$. Consequently the normalized slack on $J$ in $F$ lifts to a single global slack. The [formal proof](../Lean/WinterTwoLevel.lean) also derives the required intersection property by pinning additional zeros while preserving strict positivity at the specified vertex.

Suppose extension fails. Take an inclusion-minimal failing face $Q$ and a facet $F$ of $Q$ on which extension to $Q$ fails. Such an adjacent failure exists by composition along chains. All proper faces of $Q$ have the extension property, so a binary effect $f$ on $F$ fails. Constants extend. For nonconstant $f$, choose a facet of $F$ containing its zero face. Subtract that facet's normalized slack. The remainder is binary and its support shrinks strictly. Iteration decomposes $f$ as a sum of slacks with disjoint supports on $F$.

Lift those slacks to $P$ and let $g$ be their sum. On $Q$ the only freedom left is a multiple of the normalized height of $F$, hence a constant shift on $Q\setminus F$. Since no shift works, there are two vertices $x,y$ there with $g(x)-g(y)>1$. Two different summands must each have values $1,0$ at $x,y$, respectively. Let $A,B$ be their zero facets in $P$. Disjointness on $F$ gives the first condition of (I). The vertices $x,y$ give the other two. The [formal extraction](../Lean/WinterRowPair.lean) needs only the two increasing rows and obtains them recursively, without listing all the summands.

Conversely, choose $x,y$ as in (I) and let $r,s$ be the slacks of $A,B$. Then $r+s$ is binary on $F$ and is 2 at $x$ and 0 at $y$. Every affine extension of its restriction has that same difference, because $x,y$ have equal height relative to $F$ inside $Q$. This rules out extension to $[0,1]$ even on $Q$.

## Exact local norm certificate

With $h$ the normalized height of $F$ in $Q$, let $u=2(r+s)-1-h$. Thus $|u|\le1$ on $F$, $|u|\le2$ on $Q$, and any affine $v$ agreeing with $u$ on $F$ has $v(x)-v(y)=4$. The least attainable extension norm on $Q$ is exactly two. The same difference gives a lower bound on $P$. For oscillation the uncentered sum $r+s$ itself attains two on $P$. See [Forbidden.witness](../Lean/WinterForbidden.lean).

The obstruction separates two questions about affine function spaces. Norm-preserving extension on every face forces numerical index one on the affine function space by [NumericalAffine](../Lean/NumericalAffine.lean). Numerical index one alone can coexist with arbitrarily large extension costs, as shown by the split graph family in [Section 4](Quantitative.md). The latter examples are paper arguments.

## Relation to existing work

The test presupposes the actual two-level realization. It makes no assertion for arbitrary geometric realizations of the same abstract face lattice. The study of binary slack matrices and product decompositions has extensive prior work, including [Aprile et al.](https://arxiv.org/abs/2106.12829). The specific issue here is an incidence obstruction for restriction of affine functions through every cover of the face lattice. The current literature search does not establish priority.

