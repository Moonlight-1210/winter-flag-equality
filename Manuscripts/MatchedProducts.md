# Binary coordinates and a product criterion

This note gives a replacement for the centrally symmetric facet argument in Section 6 of [the revised manuscript](WinterRevision.md). The same product criterion applies whenever the matching condition below arises by other means.

## A product criterion

Let \(P\) be a sharp polytope, with vertex set \(S\). Call a binary affine function *varying* if it is nonconstant on a given nonempty subset \(T\subseteq S\). Suppose every vertex \(x\) has a partner \(a\in T\) agreeing with it on all varying functions. Partners of members of \(T\) can be taken to be themselves. Fix \(b\in T\) and put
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

The condition is also necessary when \(T\) is the vertex set of a product factor through a vertex. On a product, every binary affine function varies on at most one factor, since two variations would give width at least two. The partner can therefore be chosen by keeping the coordinate in that factor \(T\) and fixing the complementary coordinate.

## A centrally symmetric bottom facet

Let \(F\) be a centrally symmetric facet of \(P\), and take \(T=S\setminus F\). A height function vanishes on \(F\) and is one on \(T\). Write \(v^*\) for the antipode of \(v\) in \(F\).

For any varying binary affine function \(h\), both level sets are facets of \(P\). To see this for level zero, note first that \(h\) is nonconstant on \(F\), since any affine function constant on \(F\) is constant on \(T\). Thus \(h(v)+h(v^*)=1\) on the bottom. If an affine function \(w\) vanishes at the zeros of \(h\), then its value on the bottom ones is constant, by the constant sum \(w(v)+w(v^*)\). Subtracting this constant times \(h\) kills \(w\) on \(F\) and at a top zero, hence everywhere. This proves the facet assertion. Apply it also to \(1-h\).

Fix a bottom vertex \(v\). Choose an affine objective with unique minimum \(v\) on the bottom and a unique minimum \(a\) on top. Such a choice follows from a small perturbation. Its unique bottom maximum is \(v^*\). Subtract a sufficiently large multiple of height so that the entire top lies below the bottom. The global extrema are now \(a,v^*\). By coverage, the level facet through \(v\) of each varying \(h\) must contain \(a\), since it misses \(v^*\). Thus \(v\) and \(a\) agree on all varying functions. The product criterion applies.

If \(T\) is a singleton then \(P\) is a pyramid over \(F\). Otherwise both factors are proper exposed faces, so induction and closure under products suffice. This proof does not require a decomposition of the bottom facet or a generic normal fan argument.

## Formal scope

[WinterMatchedProduct.lean](../Lean/WinterMatchedProduct.lean) proves the vertex sum identity, the independence of direction spaces and the exposure of \(B_b\). When \(T\) is the upper layer, its exposure follows directly from the height function. The converse characterization for arbitrary \(T\) above is a paper observation. [WinterCentralFacet.lean](../Lean/WinterCentralFacet.lean) proves the matching assertion and the full induction step for an actual centrally symmetric exposed facet, including the singleton case. [WinterHannerJoin.lean](../Lean/WinterHannerJoin.lean) and [WinterHannerFace.lean](../Lean/WinterHannerFace.lean) supply the two geometric closure properties.
