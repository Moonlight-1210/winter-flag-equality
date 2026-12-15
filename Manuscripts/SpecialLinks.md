# Special simplices, exposed links and canonical summands

Let $P$ be a positive-dimensional two-level polytope with vertex set $S$. Write $s_F$ for the normalized slack of its facet $F$, zero on $F$ and one on the other vertices. Identify faces with their vertex sets where convenient. Assume a point $o$ has $s_F(o)=1/r$ for every facet. We regard a point as the corresponding evaluation functional on affine functions.

Two vertices are **compatible** if every facet contains at least one of them. Each vertex is omitted by some facet, so this defines a simple graph. A clique $U$ is equivalently a subset with $|U\setminus F|\le1$ for every facet. A special simplex is a subset with equality everywhere. These simplices need not be faces of $P$.

## Completion and links

**Theorem 1.** Every clique extends to a special simplex. The maximal cliques are exactly the special simplices, all have size $r$, and all have barycenter $o$.

**Proof.** The functional $p=ro-\sum_{u\in U}u$ takes values zero and one on the normalized slacks. Any functional with this property is a sum of distinct vertices. Indeed, it is positive since the facet slacks generate the cone of nonnegative affine functions. If nonzero, it has positive mass on the constant one and normalizing it gives a point of $P$, by separation. Choose a vertex with positive coefficient in a convex decomposition of this point. Every slack killed by the functional vanishes at this vertex, so subtracting the vertex with coefficient one preserves the binary condition and strictly decreases the number of positive rows. This proves the assertion by induction. A vertex cannot occur twice since some slack has value one there.

The residual sum for $p$ is disjoint from $U$ by the same slack test. Combining the sums gives $ro=\sum_{t\in T}t$ and evaluation on one gives $|T|=r$. Evaluating the slacks shows $T$ is special and cannot be enlarged. Each member is singled out by a slack restricted to $T$, proving affine independence. Applied to any special simplex the completion therefore returns the original set. ∎

For a clique $U$ put

$$
W(U)=\bigcap_{F\colon U\not\subseteq F}F
$$

with the empty intersection taken inside $S$. This is precisely the set of vertices compatible with every vertex in $U$. It is disjoint from $U$.

**Theorem 2.** If $|U|\le r-2$, the link of $U$ in the clique complex is the compatibility complex of the exposed face on $W(U)$. That face has common slack parameter $r-|U|$. Every facet of $P$ containing $U$ cuts a facet of the link face. If $|U|=r-1$, the link has exactly one vertex.

**Proof.** Write $W=W(U)$. Every completion $T$ satisfies $T\setminus U\subseteq W$, so $W$ is nonempty for $|U|<r$ and exposed by the sum of the slacks in its definition. If only one vertex remains, any choice $x\in W$ completes $U$ and $x=ro-\sum_{u\in U}u$, proving uniqueness.

Suppose at least two vertices remain. For a facet $F$ containing $U$, its trace on $W$ is nonempty and proper, by testing it on $T\setminus U$. If the trace is strictly contained in a proper face $G$ of $W$, take $x\in G\setminus F$. Choose a facet $J$ of $P$ containing $G$ but missing a specified vertex of $W\setminus G$. This is possible since every proper face is the intersection of its containing facets. Hence $U\subseteq J$. Complete $U\cup\{x\}$ to a special simplex. Its remaining vertices lie in $W\cap F\subseteq G$ since $x$ already accounts for the unique omission from $F$. The entire simplex then lies in $J$, a contradiction.

Every facet of $W$ is the trace of an ambient facet, necessarily one containing $U$. Thus a subset $V\subseteq W$ is special on $W$ precisely when $U\cup V$ is special on $P$. The same counting argument with inequalities gives the clique assertion. The barycenter of $T\setminus U$ supplies the common center on $W$. ∎

## Recovering sharp summands from facet incidences

**Theorem 3.** Suppose $r>2$. If $P$ is a Hanner face up to affine equivalence, every two vertices, including a repeated vertex, have a common compatible neighbor. More generally, suppose $P$ is a free sum about $o$ of at least two positive-dimensional Hanner faces in complementary directions. Each summand is a connected component of the compatibility graph, with diameter at most two. In particular, the summand of $x$ is

$$
\{y\in S: W(\{x\})\cap W(\{y\})\ne\varnothing\}.
$$

**Proof.** Two disjoint nonempty faces of a Hanner body can be separated by a linear functional bounded by one in absolute value and constant $+1,-1$ on the two faces. This is classical. For a direct proof, in a product the faces are products and are disjoint in some coordinate. In a free sum restrict to each summand. If both traces are nonempty use induction, if only one is nonempty use its signed supporting functional, and otherwise use zero. The linear forms combine in independent subspaces and agree with the desired signs on the generating vertices of both faces. Segments are immediate. Since faces of faces are faces, restriction, affine transport and rescaling give an affine effect separating disjoint faces of any Hanner face.

If $W(\{x\})$ and $W(\{y\})$ are disjoint, take such an effect $u$ equal to one on the first and zero on the second. Completions through $x$ and $y$ respectively give

$$
r u(o)=u(x)+r-1=u(y).
$$

This is impossible for $r>2$. This part only needs the separation property for disjoint faces.

In the free sum each facet is the join of one facet from each summand. Indeed a nonzero maximizing functional has positive maximum and a maximal proper face must include a maximal proper trace from every summand. Conversely independent normalized supporting functionals realize each such choice. Thus two vertices in distinct summands can be simultaneously omitted. Within each summand compatibility is exactly the intrinsic relation. Restricting normalized slacks gives the same common value on each summand, so the first part applies within it. The diameter bound and the formula follow. For $r=2$ the square already has two disjoint diagonal edges as its compatibility graph. ∎

This recovers the sharp blocks in [the high cost theorem](HighCost.md) from the facet incidence matrix, including the sufficiency examples at cost two.

## Perfect graphs

Let $G$ be a nonempty perfect graph. The facets of its stable set polytope come from nonnegativity and from maximal cliques. The coordinate equations for a common center force all coordinates to be $1/r$, and a maximal clique $C$ forces $|C|=r-1$. Thus such a center exists exactly when all maximal cliques have the same size $q$. The special simplices are precisely the unordered partitions into $q+1$ stable sets allowing one empty class. Coordinates enforce the partition and each maximal clique misses exactly one class. This recovers the coloring construction of [Ohsugi and Hibi, Theorem 3.1(b)](https://arxiv.org/pdf/math/0503666#page=6).

In these terms a partial choice consists of disjoint stable sets with every maximal clique missing at most one chosen set. After $t$ choices the remaining induced graph has clique number at most $q+1-t$, by enlarging each clique to an original maximal clique. Perfection permits completion by coloring. The link face has coordinates zero on the deleted vertices and imposes equality on the maximal cliques missed by one choice. In particular the link of the empty stable set consists of stable sets meeting every maximal clique.

For the complementary graph the analogous optimal colorings correspond to minimum clique partitions. The blocks are all maximum cliques if $|V(G)|=\alpha(G)\omega(G)$, since then the $\alpha(G)$ blocks must all have size $\omega(G)$. Uniform size of maximal cliques alone does not force this equality. For instance the path on three vertices has two edges as maximal cliques and an odd number of vertices.

## Prior work and verification

The special simplex terminology is due to [Athanasiadis](https://arxiv.org/abs/math/0312031). In normalized slack coordinates a two-level body is a cube section. With the induced lattice, [Sullivant's characterization](https://arxiv.org/abs/math/0412535) places it among compressed polytopes. The equivalence between Gorensteinness and the existence of a special simplex, and the decomposition of the interior lattice point at the codegree, are in [Ohsugi and Hibi, Theorem 0.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i2n4/pdf/). Here the codegree equals $r$. In a decomposition of any interior lattice point of a dilation, each slack sum is at least one. A positive linear combination of normalized slacks giving the constant one has coefficient sum $r$ by evaluation at $o$, forcing dilation at least $r$. The sum of the vertices of a special simplex realizes this dilation. [Batyrev and Nill](https://arxiv.org/abs/math/0703456) study special simplices in the wider setting of Gorenstein duality and Cayley polytopes.

Algebraically our clique complex is the [squarefree divisor complex of Bruns and Herzog](https://www.home.uni-osnabrueck.de/wbruns/brunsw/pdf-article/SimpSemi.published.pdf#page=2) at the sum of the homogenized vertices of any special simplex. Theorem 1 follows readily from normality and the binary facet values, so we make no independent priority claim for the completion principle. The simplicial complex itself cannot be Gorenstein* because a codimension-one face has a singleton link, whereas a homology sphere requires a zero-dimensional sphere there. See [Remark 3.6 on the homology sphere convention](https://arxiv.org/pdf/1601.02793#page=11). The disjoint-face separation used in Theorem 3 belongs to the classical three-ball intersection theory, see [Lima, Theorem 5.1](https://archive.ymsc.tsinghua.edu.cn/pacm_download/116/7345-11512_2006_Article_BF02384471.pdf#page=10) and the [1981 publication record](https://link.springer.com/article/10.1007/BF02384471).

The searches through 15 December 2026, including a separate search of recent preprints, did not locate the exact exposed-link statement or the common-neighbor recognition formula above. This leaves their priority open. The main distinction to examine is the passage from abstract completions to actual exposed faces and then to recovering the sharp summands.

Lean proves completion in [WinterSpecialCompletion](../Lean/WinterSpecialCompletion.lean), the facet and residual claims in [WinterSpecialLink](../Lean/WinterSpecialLink.lean) and [WinterSpecialResidual](../Lean/WinterSpecialResidual.lean), and separation in [WinterAntipodal](../Lean/WinterAntipodal.lean) and [WinterAntipodalFace](../Lean/WinterAntipodalFace.lean). [WinterSpecialDiameter](../Lean/WinterSpecialDiameter.lean) proves the common-neighbor assertion. [WinterSpecialBlocks](../Lean/WinterSpecialBlocks.lean) gives the exact formula for a marked summand in the affine gluing model, taking the remaining summands together as one block. The graph-coloring and lattice interpretations in this note are paper arguments.
