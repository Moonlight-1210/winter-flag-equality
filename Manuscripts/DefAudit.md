# Definition audit for the Winter equality theorem

The comparison is with [Winter, pages 1–2 of v1](https://arxiv.org/pdf/2610.09990#page=1). The intended classification uses **affine** equivalence of faces in their own affine spans. This convention matters when the parent Hanner polytope has larger dimension. The code retains the coordinates of the convex bodies throughout the classification.

## What is being counted

Winter counts maximal chains from a vertex through the whole polytope. In [WinterFlags.lean](../Lean/WinterFlags.lean), the order is inclusion on nonempty exposed faces, including the whole body. Mathlib's **Flag** consists of maximal chains in this order. The empty face is excluded. Adding it to each chain would leave the count unchanged. The zero-dimensional nonempty polytope has one chain.

For [WinterAllFaces.lean](../Lean/WinterAllFaces.lean), define a face by convexity and the open-segment condition. The latter is Mathlib's **IsExtreme**. Convexity must be stated separately because a union of vertices can be extreme as a subset. The theorem **exposed_iff_convex_extreme** identifies these convex faces with exposed faces on every finite convex hull. Its proof first shows that a convex extreme subset equals the intersection with its affine span, using a relative interior point. The convex hull of the remaining generators is compact and lies in the convex complement of the face inside the body. Separating it from the affine span exposes the face. Redundant generators cause no change.

The order isomorphism **allFaceIso** induces **allFlagsEquiv** on maximal chains. The theorems **finite_all_flags** and **allFlagCount_eq** prevent ambiguity from the convention that Lean's natural cardinal of an infinite type is zero. The actual geometric statements are **all_flag_inequality** and **all_flag_equality_iff**.

## Hanner bodies and faces

The usual centered recursion starts with a segment and uses Cartesian products and the convex hull of two centered bodies in complementary subspaces, up to linear equivalence. The two directions of comparison with [WinterHanner.lean](../Lean/WinterHanner.lean) are as follows.

* The constructors use independent **linear spans**. The sum map from their external direct product to the ambient space is injective, since equality of two sums puts the coordinate difference in the intersection of those spans. It carries a Cartesian product to the Minkowski sum used in **Hanner.product**. It carries the convex hull of the two coordinate copies to **Hanner.free**. Each construction therefore agrees with the usual one inside its linear span.
* In the reverse direction, **Hanner.prod** and **Hanner.free_prod** in [WinterHannerFace.lean](../Lean/WinterHannerFace.lean) build the standard coordinate models from the two inclusions. **Hanner.linear_image** transports the recursion along an injective linear map. [Hanner.linear_image_on](../Lean/WinterCentered.lean) even allows a kernel outside the source span. This covers nonstandard coordinates and embeddings into larger spaces.
* The constructors admit the point at zero and a zero-length segment. These describe the zero-dimensional base case. A zero summand has no effect on either operation because both summands contain zero and are convex. One can delete all such factors from any positive-dimensional construction. For the unrestricted classification the point is already a face of a nondegenerate segment.

The predicate **HannerFace** uses two ambient affine maps with inverse identity on the chosen face and the prescribed image. [HannerFace.iff_intrinsic](../Lean/WinterAllFaces.lean) proves that for nonempty input this means precisely the existence of a Hanner body, a nonempty convex extreme subset, and an affine equivalence of its span with the input's affine span carrying exactly one set to the other. **affine_copy_iff** proves both directions, including extension of the two intrinsic maps to ambient spaces. The auxiliary body may have larger dimension. Its Lean universe restriction loses no finite-dimensional examples by the finite-basis coordinate change in **HannerFace.of_exposed**. The centered case is separately checked in [WinterCentered.lean](../Lean/WinterCentered.lean).

## Extension and volume

[ExtendsEffects](../Lean/WinterFaces.lean) quantifies over every nonempty exposed face and every affine map on its own affine span with values in \([0,1]\) on the face. The output is an ambient affine function agreeing on that face and taking values in \([0,1]\) on the whole body. No bound is required outside the body. The ambient formulation is equivalent to the intrinsic one by ordinary linear extension. Translation and positive scaling give any nonconstant compact interval. A constant interval is handled by a constant map. **extendsEffects_iff_all_faces** replaces exposed faces by the convex open-segment definition.

In [WinterBound.lean](../Lean/WinterBound.lean) the quantity is
\[
 W(K)=(d!)^2\,\operatorname{vol}(K)\,
             \operatorname{vol}\{u:\langle z,u\rangle\le1\ \text{for all }z\in K-K\}.
\]
Here \(K-K=\{x-y:x,y\in K\}\) is the full difference body. [WinterMakai.lean](../Lean/WinterMakai.lean) checks that the polar is the width ball. The order of real inner-product arguments has no effect. The volume is Mathlib's canonical finite-dimensional Euclidean volume, normalized by **OrthonormalBasis.volume_parallelepiped** in Mathlib's MeasureTheory/Measure/Haar/InnerProductSpace.lean. The Borel-space parameter does not provide an arbitrary scale for the measure. On the full-dimensional finite hull the two bodies are compact, with the boundedness of the polar ensured by the neighborhood of zero in the difference body. The flag comparison therefore has Winter's factor \((d!)^2\), with no extra power of two. In the centered case \(K-K=2K\) yields the factor \(2^d\) in Winter's Corollary 2.

**Scope.** The formula in the flag theorem assumes that the generators affinely span the ambient Euclidean space. Lower-dimensional faces in the geometric induction can stay in their ambient spaces for extension and classification. Their volumes require intrinsic coordinates. Substituting a lower-dimensional body directly into the ambient volume expression would change the statement. The original conjecture does not prescribe a separate notion of combinatorial equivalence, and the affine interpretation above is the one tested here.
