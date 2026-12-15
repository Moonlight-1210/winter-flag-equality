# What the Lean proof establishes

This inventory concerns the 15 December 2026 development. The main endpoint is [WinterClassification.lean](../Lean/WinterClassification.lean). The formal statement is for a finite set \(S\) in a finite-dimensional real inner product space \(E\), with its Borel structure, and the hypothesis \(\operatorname{aff} S=E\). Let \(K=\operatorname{conv} S\), \(d=\dim E\). The definitions are

* [W](../Lean/WinterBound.lean) is \((d!)^2\operatorname{vol}(K)\operatorname{vol}((K-K)^\circ)\) with Euclidean volume and the inner-product polar. See [Makai.polar](../Lean/WinterMakai.lean).
* [flagCount](../Lean/WinterTheorem.lean) is the cardinality of Mathlib's maximal chains of the inclusion order of all nonempty [exposed faces](../Lean/WinterFlags.lean), with \(K\) included.
* [ExtendsEffects](../Lean/WinterFaces.lean) asks for every affine function on the intrinsic affine span of every nonempty exposed face, bounded between zero and one on that face, to have an ambient affine extension bounded between zero and one on \(K\).

The theorems **flag_inequality**, **flag_equality_iff** and **flag_strict_iff** prove the upper bound, equality if and only if ExtendsEffects, and strict inequality if and only if this property fails. These statements require no extra conditions on faces, cone measures, restriction maps or sharpness. They cover dimension zero. For a lower-dimensional embedding in a larger space one must first use intrinsic coordinates. The exposed-face convention is explicit in the formal statements.

## Dependency map

| Step | Lean sources | What is discharged |
|---|---|---|
| From hull to vertex values | [WinterPolytope](../Lean/WinterPolytope.lean), [WinterFaces](../Lean/WinterFaces.lean), [WinterCloud](../Lean/WinterCloud.lean) | Extract extreme points, expose them, compare face orders and identify interval extension with lifting on the finite system. |
| Geometric flag count | [WinterFlags](../Lean/WinterFlags.lean) | Order isomorphism to actual faces and equivalence of maximal chains with a disjoint union over the first facet. |
| Local volume bound | [WinterShadow](../Lean/WinterShadow.lean), [WinterRecursion](../Lean/WinterRecursion.lean), [WinterFrame](../Lean/WinterFrame.lean), [WinterChart](../Lean/WinterChart.lean) | Projection by lower endpoints, null intersections, equality for restriction and changes of variables. |
| Cone balance | [WinterPyramids](../Lean/WinterPyramids.lean), [WinterPyramidMeasure](../Lean/WinterPyramidMeasure.lean), [WinterDualMeasure](../Lean/WinterDualMeasure.lean), [WinterMeasure](../Lean/WinterMeasure.lean) | Cover by pyramids, null overlaps and individual tile volumes with dual normalization. |
| Global recursion | [WinterContent](../Lean/WinterContent.lean), [WinterChains](../Lean/WinterChains.lean), [WinterEquality](../Lean/WinterEquality.lean) | Derive the calibration from these volumes including the one-point case. Induct on vertex count and pass to all exposed faces. |
| Euclidean identification | [WinterCap](../Lean/WinterCap.lean), [WinterMakai](../Lean/WinterMakai.lean), [WinterEuclidean](../Lean/WinterEuclidean.lean), [WinterBound](../Lean/WinterBound.lean) | The evaluation cone and the affine body have reciprocal changes of volume. Slice integration gives the stated \(W\). |

## Scope

The extension classification in WinterClassification is intrinsic and applies to every nonempty finite hull. Its proof is an induction by least counterexample. The order type in the final flag statements uses all nonempty convex extreme subsets, with the comparison to exposed faces proved in [WinterAllFaces](../Lean/WinterAllFaces.lean). The numerical-index note and graph gap proposal are separate mathematical investigations.

All cited top-level theorems in WinterTheorem have been compiled locally with Lean 4.33.1. Their printed axiom lists consist of propext, Classical.choice and Quot.sound. The [checker](../Lean/Verify.ps1) produces a fresh build, per-module output and source hashes. The mathematical priority of the characterization and method is under [separate review](PriorityAudit.md).

## Geometric classification checkpoints

* [WinterHanner](../Lean/WinterHanner.lean) proves an auxiliary linear extension theorem for proper exposed faces of a centered Hanner polytope by induction on products and free sums. [Winter.HannerFace.equality](../Lean/WinterHannerFace.lean) proves the sufficient direction of the conjecture for an affine copy of any nonempty exposed face, with no finite presentation supplied by the caller. The definition uses two ambient affine maps inverse on the face. The ambient dimension of the Hanner polytope may exceed that of the input.
* [Polar flags](../Lean/WinterPolarFlags.lean) and [polar transfer](../Lean/WinterPolarity.lean) give an equivalence of the maximal-chain types, a finite hull for the polar and preservation of the extension property under Euclidean polarity for full-dimensional centrally symmetric polytopes centered at the origin.
* [WinterBinary](../Lean/WinterBinary.lean) derives the half-space presentation from all binary effects of each nonsingleton sharp face. [WinterPartition](../Lean/WinterPartition.lean) constructs the block data from a partition closed under projecting affine functions onto each part. [Winter.flag_join_step](../Lean/WinterJoinStep.lean) derives the detachment or signed selection alternative on actual vertices from flag equality. [WinterNegative](../Lean/WinterNegative.lean) eliminates proper selections in the reflected case assuming indecomposable parts. [WinterPositive](../Lean/WinterPositive.lean) does the same for the translated layer. [WinterAtoms](../Lean/WinterAtoms.lean) constructs the required finest partition. [WinterLayers](../Lean/WinterLayers.lean) and [WinterHannerJoin](../Lean/WinterHannerJoin.lean) give the geometric conclusions. Thus [Winter.join_facet_step](../Lean/WinterJoinFacet.lean) derives Hanner-face membership or central symmetry for a sharp hull with a join facet, assuming Hanner-face membership for its nonempty proper exposed faces.
* [WinterRectangle](../Lean/WinterRectangle.lean) and [WinterMixed](../Lean/WinterMixed.lean) give a codimension obstruction for mixed facets. [WinterRetract](../Lean/WinterRetract.lean) proves that extension descends to affine retracts, including both factors of the synchronized product. [WinterPolarProducts](../Lean/WinterPolarProducts.lean) rules out simultaneous product presentations of two polar blocks under its dimensional and coordinate hypotheses.

A clean build from the Git archive of [b6a111a](https://github.com/Moonlight-1210/winter-flag-equality/commit/b6a111ab795bf35d7c0104111fe12c3157b5d773) passed for all 37 Lean files in that revision. This check predates the classification checkpoints above.


## Minimal counterexamples

The [53-module build of 0551d57](../Checks/0551d57/README.md) passed with zero warnings. Follow-up developments below extend this snapshot.

* [WinterDecompose](../Lean/WinterDecompose.lean) derives the central, product and join alternatives for a Hanner face from the geometric definition. [WinterMinimal](../Lean/WinterMinimal.lean) selects a counterexample of least intrinsic dimension if any exists, transferring it to a full-dimensional Euclidean realization. Descent permits lower-dimensional hulls in other ambient spaces.
* [WinterMatchedProduct](../Lean/WinterMatchedProduct.lean) and [WinterCentralFacet](../Lean/WinterCentralFacet.lean) show that a counterexample of least dimension cannot have a centrally symmetric facet. The mechanism matches bottom and top vertices on all binary affine coordinates varying on the top.
* [Winter.reduction](../Lean/WinterReduction.lean) gives two possibilities for every facet of a minimal counterexample. It is either a nontrivial product of Hanner faces or a join with centrally symmetric **whole body**. The reduction also gives existence of a facet. The final steps are given below.
* [WinterHannerPolar](../Lean/WinterHannerPolar.lean) proves relative polar closure. [WinterOpposite](../Lean/WinterOpposite.lean) gives a separation result for disjoint exposed faces. [WinterRigidity](../Lean/WinterRigidity.lean) treats the mixed-face matching condition from [the new note](MixedRigidity.md).


## Closing the induction

The [62-module build](../Checks/e74a690/README.md) predates the final steps.

1. [WinterCentered](../Lean/WinterCentered.lean) and [WinterCentralJoin](../Lean/WinterCentralJoin.lean) handle the centered join case by polar induction on nonempty proper lower-dimensional configurations. [WinterOnlyProducts](../Lean/WinterOnlyProducts.lean) now produces a least counterexample whose facets are all noncentral products.
2. [WinterProductChart](../Lean/WinterProductChart.lean) realizes a product facet as a full rectangle of vertices. [WinterNoProduct](../Lean/WinterNoProduct.lean) excludes products in either projection. [WinterWidthDrop](../Lean/WinterWidthDrop.lean), [WinterNoJoin](../Lean/WinterNoJoin.lean) and [WinterSyncCenter](../Lean/WinterSyncCenter.lean) force both projections to be centrally symmetric.
3. [WinterSyncChart](../Lean/WinterSyncChart.lean) obtains both smaller Hanner faces and transports synchronized products through one common change of height. [WinterCenterChart](../Lean/WinterCenterChart.lean) normalizes each block into a centered Hanner polytope with a spanning supporting level.
4. [WinterPolarChart](../Lean/WinterPolarChart.lean) constructs the product polar coordinates. [WinterDualTransfer](../Lean/WinterDualTransfer.lean) and [WinterPolarAudit](../Lean/WinterPolarAudit.lean) transfer the obstruction back to the original extension problem. Thus **rectangle_false** eliminates the remaining case.
5. [WinterClassification](../Lean/WinterClassification.lean) proves **extension_iff_hannerFace**, **conjecture_3_ii**, **conjecture_3_i** and **strict_iff_not_hannerFace**. The last two equality formulas use the difference body in part (ii) and the ordinary polar with the factor \(2^d/(d!)^2\) in part (i). In the latter statement the center is the origin.


## Results beyond classification

* [WinterTwoLevel](../Lean/WinterTwoLevel.lean) lifts a facet row from an arbitrary face. [WinterEffectExtreme](../Lean/WinterEffectExtreme.lean) proves the convex hull and lifting criteria for extreme effects in the ambient affine function space.
* [WinterRowPair](../Lean/WinterRowPair.lean), [WinterForbidden](../Lean/WinterForbidden.lean) and [WinterIncidence](../Lean/WinterIncidence.lean) prove a local cost-two certificate and the incidence classification. [WinterFlagLower](../Lean/WinterFlagLower.lean) establishes the flag and interval counts. [WinterPropagation](../Lean/WinterPropagation.lean) includes the factorial propagation inequality under a counting hypothesis and the binomial estimate.
* [NumericalBall](../Lean/NumericalBall.lean) proves a slab estimate without norm attainment and a graph norm lower bound. [NumericalGraph](../Lean/NumericalGraph.lean) gives equality for the index and the rank-one index under the graph and functional hypotheses. [NumericalAffine](../Lean/NumericalAffine.lean) derives numerical index one from extension on actual finite hulls. [NumericalSimultaneous](../Lean/NumericalSimultaneous.lean) proves the uniform lower bound $(5-\sqrt{17})/2$ under the three hypotheses stated in the numerical-index note. The scalar measure-theoretic case is handled in the subsequent modules below.


[WinterCaps](../Lean/WinterCaps.lean) proves the volume lost by cutting off two caps and transfers this loss to a facet step. [WinterChainLoss](../Lean/WinterChainLoss.lean) discharges the counting hypothesis. [WinterFlagGap](../Lean/WinterFlagGap.lean) supplies **two_level_flag_gap** and **two_level_rigidity**. The additional hypothesis beyond the finite spanning presentation and exclusion of Hanner faces is two-levelness. The dimension-only bound is absolute.

[WinterCartesian](../Lean/WinterCartesian.lean) gives the binary matching criterion for Cartesian decompositions on two-level configurations. [NumericalBump](../Lean/NumericalBump.lean) gives the base estimate for a graph norm with a local perturbation hypothesis.


## Checked snapshots and subsequent extensions

The [96-module build](../Checks/73bf4e0/README.md) covers the classification, incidence criterion and flag gap, with zero warnings and 407 axiom reports. The first attempt at an earlier classification snapshot stopped because a word in an English comment triggered the proof-escape scanner. The comment was rephrased and the entire 96-module archive was checked from scratch with the same scanner.

The [116-module incremental check](../Checks/3f9e79e/README.md) covers the following additional results, with 95 unchanged modules, 21 rebuilt, zero warnings and 467 axiom reports.

* [WinterIntrinsicBound](../Lean/WinterIntrinsicBound.lean) bounds the extension norm by $\max(1,\lfloor d/2\rfloor)$, with $d$ the actual affine dimension. [WinterEvenExtremal](../Lean/WinterEvenExtremal.lean) and [WinterHalfGap](../Lean/WinterHalfGap.lean) prove the extremal row criterion and the half-unit improvement when that criterion fails.
* [NumericalAtomless](../Lean/NumericalAtomless.lean) proves the exact scalar formula for a measurable sign times a finite weakly regular Borel measure with null singletons on a compact Hausdorff space. The result applies to the closed graph of the integral on continuous functions, for total variation greater than one.
* [NumericalImproved](../Lean/NumericalImproved.lean) proves the lower bound $9/20$ for simultaneous constraints. [NumericalThree](../Lean/NumericalThree.lean) and [NumericalFive](../Lean/NumericalFive.lean) produce actual real Banach spaces satisfying the hypotheses with indices at most $10/21$ and $28/59$, respectively. The exact $28/59$ value concerns the witness operator's numerical radius. The corresponding index bounds need no assumption of attainment.


## Further modules

* [WinterCircuit](../Lean/WinterCircuit.lean) proves spanning, the vertex set and its cardinality, two-levelness, the specified facet and its exact minimum extension bound $k$ for an explicit $2k$-dimensional convex hull. [WinterHamming](../Lean/WinterHamming.lean), [WinterSimultaneous](../Lean/WinterSimultaneous.lean) and [WinterLinearExtreme](../Lean/WinterLinearExtreme.lean) compare two kinds of extension from simplex facets.
* [NumericalInterpolation](../Lean/NumericalInterpolation.lean) and [NumericalFamily](../Lean/NumericalFamily.lean) give strict finite interpolation and realize every numerical index $r\in[1/2,1)$ together with rank-one index $r$ on a scalar graph over the same unit interval.
* [NumericalMean](../Lean/NumericalMean.lean) and [NumericalMeanGraph](../Lean/NumericalMeanGraph.lean) treat mean constraints and construct a Banach space with the graph norm. [NumericalMeanFive](../Lean/NumericalMeanFive.lean) proves strict finite interpolation and both bounds for the example on forty intervals with five isolated points. [NumericalFaceThreshold](../Lean/NumericalFaceThreshold.lean) proves an exact criterion for the single fixed-mean interpolation operator. Later modules [NumericalRetraction](../Lean/NumericalRetraction.lean) and [NumericalThresholdStates](../Lean/NumericalThresholdStates.lean) prove the state-space connection and the geometric threshold at parameter zero.


The [126-module incremental run](../Checks/d3b9c4a/README.md) covers the above modules. It reused 112 unchanged modules and compiled 14, with no warnings and 507 axiom reports.

Newer additions include [NumericalContinuity](../Lean/NumericalContinuity.lean), [NumericalMeanPath](../Lean/NumericalMeanPath.lean) and [NumericalBoundary](../Lean/NumericalBoundary.lean) for the continuum of exact indices, plus [NumericalThresholdGraph](../Lean/NumericalThresholdGraph.lean), [NumericalThresholdFive](../Lean/NumericalThresholdFive.lean) and [NumericalRetractFive](../Lean/NumericalRetractFive.lean) for strict thresholds on the explicit mean system. [WinterSunColumns](../Lean/WinterSunColumns.lean) verifies the binary distances of the 3-sun example. [WinterColorEstimate](../Lean/WinterColorEstimate.lean), [WinterColorGraph](../Lean/WinterColorGraph.lean) and [WinterColorRound](../Lean/WinterColorRound.lean) prove the finite perfect graph rounding bound.


The [136-module incremental check](../Checks/87ce36a/README.md) had zero warnings and 545 axiom reports. The next set of files includes the state-space results [NumericalMilman](../Lean/NumericalMilman.lean) and [NumericalStates](../Lean/NumericalStates.lean), and the [actual 3-sun hull and separation theorem](../Lean/WinterSunGap.lean) for the two extension costs.


The [142-module clean build](../Checks/243682b/README.md) used a fresh Git archive. The subsequent [176-module incremental build](../Checks/b86dcc4/README.md) includes every proof through [the optimal simultaneous extension theorem](FirstLinear.md) Sections 1–4, [the local simplex theorem](SimplexStar.md) excluding the density and volume estimates, [numerical-index compression](../Lean/NumericalCompression.lean) at the level of finite tests and [the actual exposed-face profile](../Lean/NumericalProfile.lean). This run compiled 34 new modules, reused the 142 unchanged ones, and returned 667 explicit axiom lists and no warnings.

[WinterBothJoins](../Lean/WinterBothJoins.lean) proves that the opposite face must also split as a join at a first failure of cost greater than two. [WinterCircuitIndex](../Lean/WinterCircuitIndex.lean) shows that index one coexists with unbounded extension costs. [NumericalExactFive](../Lean/NumericalExactFive.lean) resolves the endpoint values left open by the earlier upper bounds. [NumericalAttainment](../Lean/NumericalAttainment.lean) gives actual norm-one minimizing operators for the ordinary and rank-one indices of the general finite mean model.

[192 modules](../Checks/0613648/README.md) and [200 modules](../Checks/d304913/README.md) passed incremental verification. Subsequent files include [WinterBottomCut](../Lean/WinterBottomCut.lean), [WinterSpecialSimplex](../Lean/WinterSpecialSimplex.lean), [WinterFirstCenter](../Lean/WinterFirstCenter.lean), and the universal lower estimate under the [simultaneous observation hypotheses](NumericalEnvelope.md). The complete equivalence in [HighCost](HighCost.md) is separate from Winter's conjectures and is not yet fully formalized.

The [215-module check](../Checks/4d54705/README.md) and [241-module check](../Checks/0f4efa4/README.md) were incremental. The latter includes [the one-facet recognition theorem](../Lean/WinterRidgeCriterion.lean), its [uniqueness statement](../Lean/WinterRidgeRecovery.lean), and [sharpness of the individual blocks](../Lean/WinterSharpBlocks.lean). The subsequent [high-cost equivalence](../Lean/WinterHighClassification.lean) proves the complete criterion using vertex partitions and independent affine prescriptions through one common interior point. This supersedes the earlier note on pending assembly.
