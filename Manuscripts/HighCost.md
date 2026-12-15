# Minimal obstructions of cost greater than two

*The classification and uniform cost conclusions have [Lean proofs](../Lean/WinterHighClassification.lean). This research draft remains under review. All polytopes and affine function spaces here are real and intrinsic.*

## 1. Statement

Call a polytope sharp when equality holds in Winter's flag inequality. We use the equivalence with being an affine copy of a Hanner face and with norm-preserving extension from all faces. A minimal obstruction is a nonsharp two-level polytope all of whose nonempty proper faces are sharp. For a facet $F$ of $Q$, let $\lambda(F,Q)$ denote the cost of extending each unit affine function separately and let $\Lambda(F,Q)$ denote the minimum norm of a linear right inverse.

A special simplex with $r$ vertices in a polytope means that every facet contains exactly $r-1$ of these vertices. We require the vertices to be vertices of the polytope. The concept is classical, going back to Athanasiadis. See [de Wolff, Section 1](https://arxiv.org/pdf/1009.6158#page=1) and [the compressed-polytope criterion in Proposition 3.1](https://arxiv.org/pdf/1302.2899#page=9). No lattice choice is needed here.

**Theorem.** For any integer $k\ge3$ the following two conditions on $Q$ are equivalent.

1. $Q$ is a minimal obstruction and has a facet $F$ with $\lambda(F,Q)=k$.
2. $Q$ is affinely equivalent to a free sum of at least two positive-dimensional Hanner faces in complementary subspaces. In each summand there is a special simplex with $k+1$ vertices, and the sum identifies their barycenters.

Moreover **every** facet of such a $Q$ has $\lambda=\Lambda=k$. These conclusions require no simplex hypothesis on $F$. The sufficiency of the construction holds also for $k=2$. The necessity argument uses $k>2$.

A free sum here is the convex hull of the summands, each with the origin in its relative interior. A proper face is a join of proper faces of contributing summands. Its facets are obtained by taking one facet from every summand and forming their join. Indeed a nonzero objective has positive maximum and exposes just the faces attaining this common maximum. The dimensions in a join add with one extra dimension per additional participating factor.

## 2. Common slack values and special simplices

On a positive-dimensional two-level polytope $B$, denote the normalized facet slacks by $s$. A point $o$ satisfying $s(o)=1/r$ for all these slacks is interior. It is exactly the barycenter of a special simplex with $r$ vertices. One implication follows by averaging the zero and one values. For the other, consider the positive functional $r\operatorname{ev}_o$ on $A(B)$. It takes value one on each normalized slack. Every positive functional is a nonnegative combination of vertex evaluations, by normalizing its mass and separating from the convex hull of the evaluations. Choose a vertex with positive coefficient and subtract its evaluation with coefficient **one**. The result is still nonnegative on every facet slack because the old values are zero or one and a slack previously zero vanishes at the chosen vertex. This suffices for positivity since these slacks generate the cone of nonnegative affine functions. At least one slack drops to zero, so iteration terminates. The selected vertices are distinct, every facet misses exactly one, and they are affinely independent since each selected vertex is separated from all the other selected vertices by some slack. Evaluation on the constant one gives their number $r$.

We also use the following elementary separation fact. If two positive functionals $p,q$ on $A(B)$ have $p(s)q(s)=0$ for all normalized facet slacks, then some effect $u$ has $p(u)=p(1)$ and $q(u)=0$. Express one as a nonnegative sum of slacks and retain exactly the summands killed by $q$. All discarded terms are killed by $p$. This needs no special structure of $B$.

## 3. Extension in the presence of a common slack value

Suppose $B$ has a point $o$ with common value $1/r$, where $r\ge3$. For a facet $F$ with height $h$ and a vertex $z$ outside $F$ put
$$
       p_z(f)= r\widetilde f(o)-\widetilde f(z),\qquad f\in A(F).
$$
This is well-defined since the difference between extensions is a multiple of $h$. On each normalized slack $s$ of $F$, use its lift $g_s$ given by the other facet through its zero ridge. Then $p_z(s)=1-g_s(z)$ is zero or one. Positivity follows from cone generation. For a point facet positivity follows directly from the mass $r-1$. Extending $f$ by subtracting $r\widetilde f(o)h$ from an arbitrary linear prolongation gives a linear section with upper layer values $-p_z(f)$, so $\Lambda(F,B)\le r-1$.

If $B$ is a minimal obstruction and $F$ fails, use a witnessing pair $x,y$ from [the first failure theorem](FirstLinear.md). No ridge neighbor can contain both, so $p_x(s)p_y(s)=0$ for every $s$. By the separation fact, the difference $p_x-p_y$ takes value $r-1$ on some effect. Doubling this effect and subtracting one gives $\lambda\ge r-1$. Thus **every failed facet in a minimal obstruction with common slack value $1/r$ has cost exactly $r-1$**.

For a free sum as in condition 2 with $r=k+1$, a normalized facet slack is obtained by assembling the chosen normalized slacks of the summands. They agree at the origin. This proves two-levelness and the common slack condition. All proper faces are sharp by closure under joins. For any facet $F$ pick a top vertex in each of two different summands. The normalized slack of a ridge neighbor of $F$ is unchanged on all but one summand, since adjacent facets change exactly one component. Thus at least one of the chosen vertices always has value one on that slack. The same separation argument gives $\lambda=\Lambda=r-1$. In particular the free sum is a minimal obstruction. This proves sufficiency.

## 4. Matching the two layers

Now assume condition 1. Put $H=V(Q)\setminus V(F)$, the vertices of the opposite face. Write $D_{xy}(f)=\widetilde f(x)-\widetilde f(y)$ on $A(F)$. By [the simultaneous cost theorem](FirstLinear.md), each pair has either $\|D_{xy}\|\le2$ or $\|D_{xy}\|=2k$. Since $2k>4$, the first relation partitions $H$ into at least two classes $H_i$. Every $g_s$ has a nonempty top zero set $Z_s$, contained in a single class by ridge exclusion. Color the facet slack $s$ by that class.

**Overlap lemma.** Suppose two facets of $F$ meet in a ridge of $F$ and their normalized slacks $s,t$ are both positive at a vertex of $F$. Then $Z_s\cap Z_t\ne\varnothing$.

Indeed, otherwise $g_s+g_t-h$ is nonnegative on $Q$. It vanishes on that ridge and on points $x\in Z_s$, $y\in Z_t$. These top points increase the affine dimension of the ridge by two, using height and the differing $g_s$ values. Thus this is a facet slack up to scale. On $F$ it takes both one and two, contradicting two-levelness. This lemma does not use minimality.

**Connectivity avoiding a vertex.** For a bottom vertex $i$, all facets of $F$ missing $i$ are connected by ridge moves through facets missing $i$. In the polar graph these are exactly the vertices outside the maximizing face of the functional indexed by $i$. Follow strictly decreasing edges until reaching the minimizing face, and use the connected graph of that face. The direct [Lean proof](../Lean/WinterRidgeChain.lean) avoids polarity. At a current facet $R$ and target $T$ both missing $i$, pick $y\in T\setminus R$. For a normalized slack $u$ on $R$, lift it to the adjacent facet of $F$. If every such adjacent facet containing $R\cap T$ and $y$ contains $i$, then
$$
             u(y)-u(i)+\sum_{j\in R\cap T}u(j)\ge0
$$
for all lifts by binarity. This functional vanishes on affine functions zero on $R$, and hence is nonnegative on all affine functions nonnegative on $R$ by cone generation. The slack of $T$ gives $-1$, a contradiction. The next facet can therefore be chosen to increase the intersection with $T$ strictly.

Consequently, all rows positive at a given bottom vertex have the same color by the overlap lemma. Every vertex has a positive row. Every top vertex belongs to some $Z_s$. Indeed if it maximized every lifted row, subtracting evaluation at any other top vertex from evaluation there would give a positive functional on $A(F)$ killing one, and hence zero. This contradicts the nonempty zero sets. Thus every color occurs at the bottom. Cutting a function down to vertices of just one color preserves affineness because every generating row is either preserved or killed. This proves $F=*_{i} F_i$ for the resulting nonempty color classes. This matching argument uses neither a classification of the join factors nor their sharpness.

## 5. Reconstructing the free sum

Identify $A(F)=\bigoplus_i A(F_i)$ by restriction. Embed the bottom vertices of each $F_i$ by evaluation in its own $A(F_i)^*$. For $z\in H_i$ define a functional on $A(F_i)$ by
$$
       p_z(f)=\widetilde f(w)-\widetilde f(z),\qquad w\in H_j,\ j\ne i,
$$
where $f$ is extended by zero to the other join factors before prolongation to $Q$. This does not depend on $w$. The normalized slacks of $F_i$ span its affine functions, and each lifted row is one on every class other than $H_i$. Hence $p_z(s)=1-g_s(z)$ for its rows. In particular $p_z$ is positive, and extend it by zero on the other summands.

For any two top vertices $x,y$ one has $D_{xy}=p_y-p_x$ by checking on all rows. Since $D_{xy}$ kills constants, the masses $p_z(1)$ are equal. Across distinct classes the functionals have disjoint coordinate blocks, so their difference has norm twice that common mass. It follows that the mass is $k$.

The desired top coordinates are $-p_z$. To verify that the coordinate change is affine, first prolong the bottom evaluation chart arbitrarily. Its top values have exactly the differences prescribed above, so adding a fixed vector times the height gives the desired coordinates. The bottom spans the hyperplane of mass one and the top has mass $-k$. Thus the chart is an affine isomorphism.

Define
$$
      B_i=\operatorname{conv}\left(\{\operatorname{ev}_v:v\in V(F_i)\}
                                        \cup\{-p_z:z\in H_i\}\right)
      \subset A(F_i)^* .
$$
The average of the $p_z/k$ for $z\in H_i$ is interior to the bottom evaluation polytope relative to mass one, since every row of the block has a zero somewhere on this class before taking complements. The bottom vertices span mass one, and the origin is a convex combination of all bottom and all top vertices with strictly positive coefficients. Hence each $B_i$ is full in its coordinate space and contains the origin in its interior. We have obtained an actual free sum.

## 6. Why the summands are sharp

All proper faces of $B_i$ are faces of $Q$, by extending an exposing objective by zero on the other blocks. In particular they are sharp. To see that the blocks themselves are two-level, complete an arbitrary facet of $B_i$ to a facet of $Q$ by taking the bottom facets in all other blocks. The normalized slack of that facet of $Q$ restricts to a normalized binary slack on each block. Its value at the origin is $1/(k+1)$, read on any other block from the heights of mass one and mass $-k$. This proves the common slack condition for every $B_i$.

If some $B_i$ were nonsharp, it would be minimal, and by Section 3 any failed facet would have cost $k$. The matching and reconstruction of Sections 4–5 therefore apply to that block. They produce a free sum of at least two blocks with the same common slack value, without requiring the summands to have been proved sharp. By the two-summand lower bound in Section 3 every facet of $B_i$ would have cost $k$. But its bottom facet has cost one. Indeed all top differences on $A(F_i)$ have norm at most two by the definition of the class $H_i$, so the off-facet values of any unit input can be centered in $[-1,1]$ by a height shift. This contradiction proves that each $B_i$ is sharp. The classification of sharp polytopes and Section 2 give condition 2.

## 7. Scope and examples

The free sum of two pyramids over three-dimensional cubes, at special-simplex barycenters, gives cost two and has no simplex facet. For cost $k\ge3$, use the join of a $(k-2)$-simplex with a three-dimensional cube in each summand. The $k-1$ simplex vertices together with opposite cube vertices give a special simplex of size $k+1$. Every facet is nonsimplicial. This illustrates why the [marked simplex classification](SimplexObstructions.md) alone is insufficient.

The elementary slack overlap lemma is formalized in [WinterRidgeOverlap](../Lean/WinterRidgeOverlap.lean). The two-distance argument, the opposite-layer join, the common integer extension costs and the Hanner classification are also formalized. The [coloring](../Lean/WinterMatching.lean) and [bottom projection theorem](../Lean/WinterBottomCut.lean) formalize Section 4. See [the special simplex criterion](../Lean/WinterSpecialSimplex.lean) and [the cost under a common center](../Lean/WinterFirstCenter.lean) for Sections 2 and 3. The [single-facet test](RidgeCriterion.md) now proves the free sum reconstruction for any nontrivial cut without invoking minimality. [WinterHighCost](../Lean/WinterHighCost.lean) and [WinterSharpBlocks](../Lean/WinterSharpBlocks.lean) give the uniform cost theorem and sharpness of every recovered distance block on actual hulls. [WinterClusterParts](../Lean/WinterClusterParts.lean) verifies that the reconstructed blocks partition the vertices. [WinterSpecialSum](../Lean/WinterSpecialSum.lean) proves necessity, and [WinterSpecialAssembly](../Lean/WinterSpecialAssembly.lean) assembles arbitrarily many summands. [WinterHighClassification](../Lean/WinterHighClassification.lean) proves the two directions and propagation of the exact costs. Special simplices, Gorenstein criteria and constructions with prescribed facets are prior work. See also [Fiorini, Fisikopoulos and Macchia](https://vissarion.github.io/publications/2L-prescribed-facet-ISCO.pdf) for two-level extensions with a sequentially Hanner facet. The claim requiring a dedicated priority check is the classification under minimal failure and an extension cost above two.

## 8. Precise formal statement

In [WinterHighClassification](../Lean/WinterHighClassification.lean), $P$ may be any finite list presented as a finite set, with redundant generators. Only actual vertices enter the partition. The term MinimalObstruction requires a nonempty two-level hull outside the Hanner-face class, with all nonempty proper faces in that class. HasFacetCost tests all real bounds for one facet, including the endpoint, on affine vertex data. SectionBound uses a single linear section on the full space of affine values. The maximum of the absolute value on a polytope equals the maximum on its vertices.

The formal free sum in [SpecialSum](../Lean/WinterSpecialSum.lean) uses complementary affine value spaces. Each part and its complement are nonempty, the parts partition the actual vertex set, and each part can be separated from the rest by independently prescribing affine data agreeing at one common interior functional. This is the dual condition proved in [the single-facet criterion](RidgeCriterion.md), Section 3. The barycenter identity is equality of linear functionals on the whole affine value space, so it determines the actual center. [WinterSpecialSimplex](../Lean/WinterSpecialSimplex.lean) checks independence separately. No simple or simplicial hypothesis is imposed. Uniformity for every facet at $k=2$ is asserted here only for the free sum construction.
