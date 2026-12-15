# Classification of minimal failures with a failed simplex facet

*Research draft. This classification is a paper proof. The preceding minimality, integer cost and ridge theorems have Lean proofs. It is not assumed that the other facets are simplices.*

## 1. Statement

Call $Q$ **minimal** if it is two-level and fails Winter's equality while all of its nonempty proper faces attain equality. Work with a distinguished simplex facet $F$ that fails extension of effects to $Q$. Write $d=\dim Q$. In coordinates of $\mathbb R^d$, let
$$
    P(\mathcal Z)=\operatorname{conv}\{e_i,\ -\mathbf1_Z :
                              i\in[d],\ Z\in\mathcal Z\}.
$$
Here $\mathcal Z$ is a family of distinct $k$-subsets of $[d]$ covering $[d]$, and the distinguished facet is $\operatorname{conv}\{e_i\}$. Require that two members of $\mathcal Z$ are disjoint. The following list classifies the marked pairs $(Q,F)$ up to affine equivalence.

**Theorem.** Every such pair is given by exactly one of the following forms up to renaming coordinates. Conversely every displayed form gives a minimal pair. Both the individual extension cost and the simultaneous linear cost of its marked facet are $k$.

1. For $k\ge3$, partition the coordinates into at least two blocks. In each block choose a core of $k-1$ coordinates and at least one remaining coordinate. Use all sets consisting of the core and one remaining coordinate of the same block.
2. For $k=2$, take the edges of a simple graph without isolated vertices admitting a matching of size two. Each triangle must meet every edge. Whenever two **nonadjacent** vertices of degree at least two have intersecting neighborhoods, these neighborhoods must coincide and have size exactly two.

The graphs in case 2 are precisely the following, subject to the matching condition.

* Disjoint unions of stars, double stars and four-cycles. A double star has two adjacent centers and one or more leaves at each.
* A triangle with leaves attached at any of its vertices, or a book of at least two triangles on a common edge with leaves attached only at the ends of that edge.
* The complete graph on four vertices.

In particular the marked simplex need not have a simplicial neighborhood. The [local simplex class](SimplexStar.md) is recovered in the nonsharp case by taking pairwise disjoint members of $\mathcal Z$.

## 2. Coordinates and the slack test

Take height $t$ zero on $F$, one on the other vertices. For each bottom vertex choose the binary slack $r_i$ of the second facet through the opposite ridge. It restricts to the $i$th barycentric coordinate on $F$, and attains zero on the other layer because the second facet is not contained in $F$. For an off-facet vertex $z$ put $Z_z=\{i:r_i(z)=0\}$. The cardinalities are constant, say $k$, since $\sum r_i$ is constant on the other layer. The affine chart with coordinates $r_i-t$ sends $F$ to the unit vectors and $z$ to $-\mathbf1_{Z_z}$. The images span since the coordinate sum is $1$ on the bottom and $-k$ on the top. Hence the chart is an affine isomorphism. The zero sets cover $[d]$, and distinct vertices have distinct sets. Conversely, for the displayed model, $t=(1-\sum z_i)/(k+1)$ and $r_i=z_i+t$. These lifts are uniquely characterized by their bottom values and by having top minimum zero. The marked pair therefore determines the family up to permutation. Every listed point is a vertex, by the two heights and extremality of the distinct cube vertices within the second layer.

For two top vertices the norm of their difference functional on $A(F)$ equals $|Z\triangle Z'|$. If this number exceeds two, the vertices witness failure and the [ridge theorem](FirstLinear.md) says that they cannot share a zero. Thus distinct sets are either disjoint or meet in $k-1$ places. Some pair must be disjoint, and $k\ge2$, by failure. Conversely a disjoint pair gives both costs $k$ by the diameter formula and the all-ones center of the binary columns.

Every affine function on the model has the unique form $a\cdot z+b t$. Nonnegativity says that $a_i\ge0$ and $b\ge a(Z):=\sum_{i\in Z}a_i$ for all $Z$. Since the sets cover, nonzero functions in this cone have $b>0$. Normalizing $b=1$, consider
$$
                  B=\{a\ge0:a(Z)\le1\quad(Z\in\mathcal Z)\}.
$$
The facets correspond to the vertices of $B$. Indeed the nonnegative affine functions spanning extreme rays are exactly those whose zeros span a facet, by perturbation on the zeros. A nonzero vertex of $B$ has a tight set, and the corresponding top slack at a set $Z$ is $1-a(Z)$. To use two-levelness to force integrality one must check the scale. A nonzero vertex $a$ has some positive coordinate $i$. The $i$th bottom value is positive. If there is a disjoint set missing the positive support, its top slack is one, fixing the scale and hence all positive coordinates at one. Without such a set, a fractional extreme point could in principle give a binary row **after rescaling**. We handle this point explicitly below. Conversely, if $B$ is integral, two-levelness follows immediately.

## 3. Cost at least three

For $k\ge3$ intersection is transitive on the family. Two sets both meeting a third share at least $k-2\ge1$ coordinates. Thus the family splits into pairwise disjoint coordinate blocks of intersecting sets, with at least two blocks. Inside a block any two distinct sets have $k-1$ common coordinates.

Here is the elementary clique argument. Fix two members $C\cup\{i\}, C\cup\{j\}$. Any further member either contains $C$ or equals $(C\setminus\{c\})\cup\{i,j\}$ for some $c\in C$. In the latter case no member can contain $C$ and a new element outside $C\cup\{i,j\}$, since it would meet that further member in just $k-2$ elements. Thus all members of the block contain the core or all lie in a common $(k+1)$-set. Singletons and pairs of members fit the core description.

In the second alternative with $m\ge3$ distinct members, the omitted coordinates are $m$ different elements. Give each omitted coordinate the value $1/(m-1)$ and all others zero. This is a vertex of $B$, since the tight equations on these $m$ coordinates have coefficient matrix $\mathbf1\mathbf1^\top-I$, which is invertible. A set from another block gives a top slack of one while a positive bottom coordinate lies strictly between zero and one. This contradicts two-levelness. We have proved the necessity of the core description.

For sufficiency take a block with core $C$ and remaining set $J$. Its polytope has vertices
$$
        e_c\ (c\in C),\qquad
        e_j,\ -\mathbf1_C-e_j\ (j\in J).
$$
The second group is a cross-polytope centered at $-\mathbf1_C/2$, because its half-diagonals are linearly independent. It is in join position with the simplex on the core. Indeed the total affine dimension is the block size, by the two heights. The origin is interior to this join, lying strictly between the simplex barycenter and the cross-polytope center. The entire model is the free sum of these blocks in independent coordinate spaces. Every proper face is a join of proper faces from the contributing blocks, by maximizing a nonzero functional and using that zero is interior. All are Hanner faces. For two-levelness, the local constraints in $B$ are $a(C)+a_j\le1$ for all $j\in J$. Their solutions are the convex hull of the coordinate vectors on the core and the whole cube on the remaining coordinates, by mixing in proportions $a(C)$ and $1-a(C)$. Taking the product over blocks proves integrality. The disjoint pair proves failure on the distinguished facet.

## 4. The scale issue at cost two

Now $\mathcal Z$ is the edge set of a simple graph $G$. If the graph is bipartite then $B$ is integral. For example, replace $a_i$ by $1-a_i$ on one side to obtain order inequalities in the unit cube. Thresholding simultaneously at a uniform level recovers the point as a convex combination of binary points.

Conversely an induced odd cycle gives a vertex of $B$ by placing $1/2$ on the cycle and zero elsewhere. The tight equations on the odd cycle uniquely fix these values. If any edge has neither endpoint on the cycle, the top slack on that edge is one and two-levelness fails. If all edges meet the cycle, the scale objection in Section 2 is real. In fact some of these nonbipartite graphs give minimal examples. We now classify them.

## 5. The integral facets

Let $A$ be an independent set. The vector $\mathbf1_A$ is a vertex of $B$ since $B\subset[0,1]^d$. Its corresponding facet has bottom vertices $b_j=e_j$ for $j\notin A$ and top vertices $t_{ij}=-e_i-e_j$ for $i\in A,\ j\in N(i)$. On this facet the affine evaluations are exactly
$$
                 b_j\longmapsto u_j,\qquad
                 t_{ij}\longmapsto v_i-u_j,
$$
with all parameters independent. Indeed one may use the ambient linear coefficients $u_j$ off $A$ and $-v_i$ on $A$. The displayed parameters give the entire value space because there are $d$ of them and the face is a facet.

Suppose nonadjacent $a,b$ have a common neighbor $j$ and two distinct neighbors $\ell\in N(a)\setminus\{j\}$ and $m\in N(b)\setminus\{j\}$. On the facet for $A=\{a,b\}$ expose a subface by setting $u_j=1$, the other $u$'s zero and $v_a=v_b=1$. The zeros are precisely the bottom vertices other than $b_j$ and the two vertices $t_{aj},t_{bj}$. On these zeros prescribe the values
$$
       u_\ell=1,\quad u_m=0,\quad
       f(t_{aj})=0,\quad f(t_{bj})=1
$$
and zero at the remaining bottom vertices. This is an affine effect there, as seen by taking $u_j=0,v_a=0,v_b=1$. Any extending effect on the facet would require $v_a=u_j$, $v_b=1+u_j$. The value at $t_{a\ell}$ gives $u_j\ge1$, whereas that at $t_{bm}$ gives $u_j\le0$. This is impossible. The existence of the three neighbor choices is exactly failure of the stated neighborhood rule.

Conversely, suppose the rule holds. On the facet for $A$, each row $i$ of degree one contributes a vertex with an independent value parameter, hence a point join factor. Among the remaining rows, neighborhoods are disjoint or identical pairs. The evaluation equations split over disjoint neighborhoods and unused bottom vertices, so the facet is a join. A single row with $s$ neighbors and the corresponding bottom points form a cross-polytope, since the sums on the $s$ pairs are the same and there are no other restrictions. For $q\ge2$ rows on the same pair of neighbors, the resulting configuration is $\Delta_q\times[0,1]$. Indeed reverse the two entries in each top row and leave the bottom row unchanged. All row differences are now equal, with independent row offsets. These conditions describe exactly the affine values on that product. Thus every integral facet is sharp.

The reversal matters. For example $K_{2,3}$ has identical three-element neighborhoods on one side but the two top rows over those three columns do not form a product with the bottom. It gives the preceding contradiction with three distinct columns.

## 6. Graph classification and the other facets

An induced cycle of length at least five violates the neighborhood rule at a pair of vertices two steps apart. Thus a graph with no triangle satisfying the rule is bipartite, by considering a shortest odd cycle. In a connected bipartite component the vertices of degree at least two induce a connected subgraph when nonempty. If there is a path of length two through three such vertices, the two ends are twins of degree two. Their two common neighbors must likewise be twins of degree two. The component is a four-cycle. Otherwise there are at most two vertices of degree at least two, giving a star or double star.

If there is a triangle, every edge meets it by Section 4. The remaining vertices form an independent set. A vertex adjacent to the three triangle vertices gives $K_4$. There can then be no other vertex, since each possible edge from outside misses one of the four triangles. If some vertex has two triangle neighbors $a,b$, it makes a second triangle on the edge $ab$. Every further outside vertex must attach only to $a,b$ since every edge has to meet both triangles. This gives the stated book and leaf forms. When all outside vertices are leaves one obtains the single triangle case. Each listed graph satisfies both rules, by inspection of its neighborhoods and triangles.

It remains to check all vertices of $B$ in the presence of triangles. For completeness, in a fractional vertex every component of the graph of tight edges on the strictly fractional coordinates must be nonbipartite, since otherwise a sufficiently small alternating perturbation of that component is possible in both signs. A tight edge with one fractional end has two fractional ends. An odd cycle of tight edges forces all coordinates in the component to equal $1/2$. A shortest odd cycle is an induced cycle, so in our graphs it is a triangle. Every edge meets this triangle. Thus there can be only one fractional component, and all remaining coordinates are zero since there are no isolated vertices and a coordinate one cannot be adjacent to a half. Conversely any half-vector on a connected induced subgraph containing a triangle, extended by zeros, is a vertex by the tight equations.

The corresponding slack has only zero and $1/2$ as values, so scaling by two gives the required two-level row. Its zero face is the join of the simplex on the outside coordinates with the convex hull of the negative edge indicators on the half-valued support. The join description follows from independent coordinates and the two distinct nonzero coordinate sums in the respective blocks. Omit the outside factor when it is empty.

The edge polytope on the support is sharp. Removing a leaf and its edge reverses a pyramid operation, because the leaf coordinate occurs only in that vertex. After removing leaves, a book of $m$ triangles has edge polytope a pyramid over $[0,1]\times\Delta_{m-1}$. The edges from a spine endpoint to a page give all product vertices. The spine edge is the apex since the sum on the two spine coordinates differs. For $K_4$ the six edge indicators form the three-dimensional cross-polytope, with complementary edges opposite. Induced triangles are covered by $m=1$. Hence every fractional facet is sharp as well.

We have checked all facets and all vertex levels. Every proper face lies in a facet, so this proves the converse in the cost two case and finishes the classification.

## 7. Verification boundary

The reductions to [integer simultaneous cost](FirstLinear.md), [ridge exclusion](../Lean/WinterRidgeLoss.lean) and [disjoint zero sets](../Lean/WinterFirstSimplex.lean) are formalized. The marked model, recovery and cost at least three classification are now formalized in [NeonSimplexModel](../Lean/NeonSimplexModel.lean), [NeonSimplexRecovery](../Lean/NeonSimplexRecovery.lean) and [NeonSimplexHighK](../Lean/NeonSimplexHighK.lean). The theorem **simplex_classification_high_k** proves the equivalence for a specified cost and marked facet. The cost two graph classification and fractional stable-set arguments remain paper results. Their ingredients are classical. The marked classification and its exact relation to first failures need a dedicated literature review. This is not a classification of all minimal polytopes without the failed simplex assumption.

[Exact enumeration scripts and outputs](../Checks/Simplex/README.md) check the graph criterion by constructing and testing actual facet traces. For 4 through 7 vertices the numbers of uncolored graph types giving minimal examples are respectively 6, 6, 14 and 18. Graphs with extra colors or coordinate labels are counted separately in the second test. No discrepancy remained after accounting for reflected top rows and half-integral rays.
