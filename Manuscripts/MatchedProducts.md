# Binary coordinates and a product criterion

This note gives a replacement for the centrally symmetric facet argument in Section 6 of [the revised manuscript](WinterRevision.md). The same product criterion applies whenever the matching condition below arises by other means.

## A product criterion

Let \(P\) be any two-level polytope, with vertex set \(S\). Every sharp polytope has this property. A binary affine function takes values in \(\{0,1\}\) on \(S\). Call it *varying on \(T\)* if it is nonconstant on a specified nonempty subset \(T\subseteq S\). Suppose every vertex \(x\) has a partner \(a\in T\) agreeing with it on all functions varying on \(T\). Partners of members of \(T\) can be taken to be themselves. Fix \(b\in T\) and put
\[
 B_b=\{x\in S:h(x)=h(b)\text{ for every varying binary affine function }h\}.
\]
Then
\[
 S+b=B_b+T,\qquad
 \operatorname{span}(B_b-B_b)\cap\operatorname{span}(T-T)=\{0\}.
\]
Both \(B_b\) and \(T\) are the vertex sets of exposed faces.

Indeed, any point of the affine hull on which all binary affine functions are binary is a vertex. The normalized facet slacks are among these functions, hence the point belongs to \(P\), and its binary values force every vertex in a convex representation to agree with it on all facet slacks. These separate points. Now if \(a\) is a partner of \(x\) and \(y\in T\), the point \(x+y-a\) has the varying values of \(y\) and the remaining values of \(x\). It is therefore a vertex. Taking \(y=b\) gives one inclusion, and taking \(x\in B_b,\ a=b\) gives the reverse. Each binary function is constant on one of the two parts, proving the intersection assertion by separation. The set \(B_b\) is cut out by simultaneous zeros of binary functions and their complements. The product equality and independence make \(T\) the other factor through \(b\), hence an exposed face as well.

Conversely, the existence of **any** set \(B\) with \(S+b=B+T\) implies the partner condition, even without two-levelness. Write \(x+b=p+a\) with \(p\in B,\ a\in T\). Then \(x+y-a\in S\) for all \(y\in T\). For a binary affine function \(h\) varying on \(T\), both \(h(x)-h(a)\) and \(h(x)-h(a)+1\) are binary. Thus \(h(x)=h(a)\). This argument concerns equality of the vertex sets under addition. The weaker assertion that \(P\) is a Minkowski sum of polytopes does not give the displayed translates inside \(S\).

## The Boolean algebra of factors

Keep \(P\) two-level and fix a vertex \(b\). Let \(\mathcal H\) consist of nonconstant binary affine functions, identified by their restrictions to \(S\). For a set \(T\) satisfying the partner condition and containing \(b\), define
\[
 D(T)=\{h\in\mathcal H:h\text{ varies on }T\}.
\]
Then \(T\mapsto D(T)\) is an order isomorphism from the family of these factors through \(b\), ordered by inclusion, onto a finite Boolean subalgebra of \(2^{\mathcal H}\).

In fact the partner map \(\pi_T\) is unique. It keeps the coordinates in \(D(T)\) and resets the others to their values at \(b\). Consequently \(T\) is precisely the set of vertices with every coordinate outside \(D(T)\) fixed at its value at \(b\). This proves order reflection. The map \(x\mapsto x+b-\pi_T(x)\) resets the complementary list of coordinates, so \(B_b\) is itself a factor and \(D(B_b)=\mathcal H\setminus D(T)\). For two factors \(T,U\), the composite \(\pi_T\pi_U\) resets exactly the coordinates outside \(D(T)\cap D(U)\). Its range is \(T\cap U\), since it fixes each vertex there. Every coordinate kept by the composite still attains both values on its range. Thus \(T\cap U\) satisfies the partner condition and \(D(T\cap U)=D(T)\cap D(U)\). The whole vertex set is a factor. Closure under complements and intersections proves the assertion, and finiteness follows from the finite number of subsets of \(S\).

There is substantial prior work on the decomposition conclusion. [Aprile et al., Lemma 17](https://arxiv.org/pdf/2106.12829#page=12) give the unique finest row partition of a matrix admitting a 1-product. In particular their result applies to the matrix of binary coordinates evaluated on the vertices. [Higashitani, Padrol and Sanyal, Theorems 1.1 and 3.2](https://arxiv.org/pdf/2605.22594#page=2) prove uniqueness of Cartesian decomposition for 0/1-polytopes and describe their deformation cones. A two-level polytope has a 0/1-realization via its normalized facet slacks. The use of the present criterion is to pass directly from matching a prescribed set of vertices to the geometry of a complementary face. No priority claim for uniqueness is intended.

## A centrally symmetric bottom facet

Assume now that \(P\) is sharp. Let \(F\) be a centrally symmetric facet of \(P\), and take \(T=S\setminus F\). A height function vanishes on \(F\) and is one on \(T\). Write \(v^*\) for the antipode of \(v\) in \(F\).

For any varying binary affine function \(h\), both level sets are facets of \(P\). To see this for level zero, note first that \(h\) is nonconstant on \(F\), since any affine function constant on \(F\) is constant on \(T\). Thus \(h(v)+h(v^*)=1\) on the bottom. If an affine function \(w\) vanishes at the zeros of \(h\), then its value on the bottom ones is constant, by the constant sum \(w(v)+w(v^*)\). Subtracting this constant times \(h\) kills \(w\) on \(F\) and at a top zero, hence everywhere. This proves the facet assertion. Apply it also to \(1-h\).

Fix a bottom vertex \(v\). Choose an affine objective with unique minimum \(v\) on the bottom and a unique minimum \(a\) on top. Such a choice follows from a small perturbation. Its unique bottom maximum is \(v^*\). Subtract a sufficiently large multiple of height so that the entire top lies below the bottom. The global extrema are now \(a,v^*\). By coverage, the level facet through \(v\) of each varying \(h\) must contain \(a\), since it misses \(v^*\). Thus \(v\) and \(a\) agree on all varying functions. The product criterion applies.

If \(T\) is a singleton then \(P\) is a pyramid over \(F\). Otherwise both factors are proper exposed faces, so induction and closure under products suffice. This proof does not require a decomposition of the bottom facet or a generic normal fan argument.

## Formal scope

[WinterCartesian.lean](../Lean/WinterCartesian.lean) proves the two-level criterion and converse for arbitrary \(T\) in **partners_iff_sum**, both exposures and independence in **Partners.product**, and the finite Boolean algebra assertion in **Partners.moves_subset_iff**, **factorAlgebra** and **factors_finite**. Lean allows distinct ambient representatives of the same coordinate. These always occur together in each support. [WinterMatchedProduct.lean](../Lean/WinterMatchedProduct.lean) applies the product identity directly to the upper layer of a sharp polytope. [WinterCentralFacet.lean](../Lean/WinterCentralFacet.lean) proves the matching assertion and the full induction step for an actual centrally symmetric exposed facet, including the singleton case. [WinterHannerJoin.lean](../Lean/WinterHannerJoin.lean) and [WinterHannerFace.lean](../Lean/WinterHannerFace.lean) supply the two geometric closure properties.
