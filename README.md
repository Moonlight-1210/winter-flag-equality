# Winter's flag inequality and affine extension

**15 December 2026.** [Winter's two equality conjectures](Lean/WinterClassification.lean) and the two-level defect bound passed a [clean 142-module Lean build](Checks/243682b/README.md) with zero warnings. The manuscript is an unrefereed research draft. Mathematical priority and correspondence with the intended definitions are under review.

The question is [Martin Winter, Conjecture 3(ii), page 2](https://arxiv.org/pdf/2610.09990). For a real polytope of dimension $d$, does equality in
$$
(d!)^2 |P| |(P-P)^\circ| \leq \mathcal F(P)
$$
characterize the nonempty faces of Hanner polytopes up to affine equivalence?

## Research manuscript

[**Equality in Winter's flag inequality and affine extension on polytopes**](JLMS/WinterEquality.pdf) is a 21-page working draft with a complete geometric argument, a worked example and a table linking the main results to Lean. See the [single-file LaTeX source](JLMS/WinterEquality.tex) and [reading guide](JLMS/README.md). The formal statements in the article are pinned to the clean [257-module check](Checks/cd16445/README.md). Zenodo preprint archive: [doi:10.5281/zenodo.25237831](https://doi.org/10.5281/zenodo.25237831).

## Reading order

* [Clean build of 257 modules](Checks/cd16445/README.md) and [incremental verification of 280 modules](Checks/982fdc0/README.md) include source hashes and explicit axiom reports. The three marked-simplex modules were developed with Antigravity CLI using Gemini 4 Neon XHigh.
* [Combined check](Checks/Combined/README.md) loads 277 modules in one process and reports axioms for fourteen key results.
* [Absorbing angles](Manuscripts/Steiner.md) gives a five-dimensional CL-space with all normalized absorbing distances in $[1,2]$. [Special links](Manuscripts/SpecialLinks.md) recovers marked Hanner summands by common neighbors.
* [Two scalar observations](Manuscripts/NumericalPair.md) bounds the optimal universal constant to within $2.5\cdot10^{-16}$. [Joint variation](Manuscripts/NumericalFamilyPath.md) treats the numerical index and rank-one index together.

* [The equality classification](Lean/WinterClassification.lean) answers Conjecture 3(ii). Start with the [definition audit](Manuscripts/DefAudit.md) and [earlier proof outline](Manuscripts/WinterRevision.md). The [priority audit](Manuscripts/PriorityAudit.md) separates related proofs and the claims under investigation.
* [High extension cost](Manuscripts/HighCost.md) classifies minimal obstructions with a failed facet of cost at least three. The [Lean equivalence](Lean/WinterHighClassification.lean) uses the [one-facet free sum test](Manuscripts/RidgeCriterion.md). [Failed simplex facets](Manuscripts/SimplexObstructions.md) has a [formal classification for cost at least three](Lean/NeonSimplexHighK.lean) and a paper argument for cost two, with [finite tests](Checks/Simplex/README.md).
* [Two numerical indices](Lean/NumericalFamilyPath.lean) vary over a set with nonempty interior while the extension and retraction profile on a prescribed nested family of faces stays fixed. [Two observations](Manuscripts/NumericalEnvelope.md) give a smaller upper bound on the optimal universal constant under simultaneous observation hypotheses.
* [Preserving constants](Manuscripts/UnitalStar.md) gives a sharp bound using Minkowski asymmetry. [Rank separation](Manuscripts/NumericalSeparation.md) exhibits numerical indices attained by rank two but not rank one.
* [Local volume losses](Manuscripts/SimplexLoss.md) gives the first two positive losses of simplex facets. This is a paper proof. [WinterBothJoins](Lean/WinterBothJoins.lean) proves that both layers split as joins when the first failed extension costs more than two.
* [The optimal linear operator](Manuscripts/FirstLinear.md) shows that individual and simultaneous extension costs coincide at every failed facet of an inclusion-minimal nonsharp two-level polytope. They are integers. See the [actual finite hull statement](Lean/WinterObstructionCost.lean).
* [Numerical compression](Manuscripts/NumericalCompression.md) reduces the numerical index and the rank-one index of a family of infinite-dimensional mean spaces to finite-dimensional inequalities. [NumericalProfile](Lean/NumericalProfile.lean) realizes the same family of affine extension thresholds with an interval of different numerical indices.
* [First failure of extension](Manuscripts/JoinLoss.md) localizes a minimal obstruction to a join of Hanner faces. [Locally simplicial facets](Manuscripts/SimplexStar.md) give equal simplex blocks, an exact flag count and face extension costs. The relative volume gap there is a paper proof.
* [One affine dependence](Manuscripts/CircuitRatio.md) gives an extremal and inverse theorem for polytopes with $d+2$ vertices, including a sequence where the relative deficit tends to zero but the extension constant tends to three. These ratio results are paper proofs.
* [Coloring](Manuscripts/Coloring.md) follows the graph interpretation of simplex facets. It gives a $13/20$ rounding guarantee for maximum weight $k$-colorable induced subgraphs of perfect graphs. [WinterColorRound](Lean/WinterColorRound.lean) checks the rounding proof.
* [NumericalSharpProfile](Lean/NumericalSharpProfile.lean) realizes every real numerical index in $[700000/1475007,1]$ on closed unital subspaces of a common $C(\Omega)$ with strict finite interpolation. Every nonempty finite-dimensional face in the state-space realization is an affine retract. See [exact endpoint indices](Lean/NumericalExactFive.lean) and [attainment by finite-rank operators](Lean/NumericalAttainment.lean). [NumericalRetractFive](Lean/NumericalRetractFive.lean) separates ordinary and unital contractive linear extension in the mean model.
* [中文进展与复核入口](Manuscripts/Progress.md) separates formal statements from open questions. See also the [241-module incremental check](Checks/0f4efa4/README.md).
* [WinterCircuit](Lean/WinterCircuit.lean) constructs two-level examples attaining the extension bound in every even dimension with only two more vertices than the dimension. [Simultaneous extension](Manuscripts/Simultaneous.md) compares the cost of separate extensions and a linear right inverse for simplex facets. [Thresholds on exposed simplexes](Manuscripts/ThresholdFaces.md) treats infinite-dimensional faces in the integral model.

* [Extension bounds](Manuscripts/ExtensionDimension.md) gives the sharp dimension estimate and a second gap near the even-dimensional maximum. [Simultaneous constraints](Manuscripts/NumericalThreshold.md) treats numerical indices below one half and finite interpolation. The five-constraint integral example, including strict interpolation and bounds on its index, is now [formalized](Lean/NumericalMeanFive.lean). [NumericalRealization](Lean/NumericalRealization.lean) establishes the compact state-space realization including all finite-dimensional faces. [A norm condition](Manuscripts/NumericalBudget.md) gives exact indices on an initial part of a fixed extension profile.
* [Incidence criterion](Manuscripts/Incidence.md) gives a finite test using two global facets and one cover in the face lattice. The test and the exact local cost-two certificate are formalized in [WinterIncidence](Lean/WinterIncidence.lean) and [WinterForbidden](Lean/WinterForbidden.lean). [WinterFlagGap](Lean/WinterFlagGap.lean) proves an absolute defect of at least $n!/3^n$ for all two-level $n$-polytopes outside the equality class. [Quantitative bounds](Manuscripts/Quantitative.md) also develops the extension norm estimates.
* [Definition audit](Manuscripts/DefAudit.md) compares the original conjecture with the flag, Hanner and affine-equivalence definitions.
* [Revised proof](Manuscripts/WinterRevision.md) develops the restriction-image formula, a symmetric induction using polar squares, a two-block obstruction and the two orientations.
* [Original classification draft](Manuscripts/WinterComplete.md) and its companion notes [mahler](Manuscripts/mahler.md), [Hanner](Manuscripts/Hanner.md), [AffineExtension](Manuscripts/AffineExtension.md) and [Noncentral](Manuscripts/Noncentral.md) preserve the earlier approach. Their status comments refer to that earlier stage.
* [Product-slice audit](Manuscripts/AuditMixed.md), [two-block audit](Manuscripts/AuditDouble.md) and [orientation audit](Manuscripts/AuditSigns.md) include checks of weakenings and additional arguments.
* [Binary coordinates](Manuscripts/MatchedProducts.md) gives the product criterion used to eliminate a centrally symmetric facet.
* [Mixed-face rigidity](Manuscripts/MixedRigidity.md) gives a shorter approach to the product branch using the normal fans of two layers.
* [Stable-set defect](Manuscripts/StableGap.md) gives a proposed sharp positive gap for graphs. [Numerical index](Manuscripts/NumericalIndex.md) gives an exact formula for a class of real function spaces with finite interpolation.
* [Literature and scope](Manuscripts/Search.md) and the [independent priority audit](Manuscripts/PriorityAudit.md) distinguish results, techniques and current limits of the search.

## Formal verification

The Lean source uses **Lean 4.33.1** and [mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Given built packages, run in PowerShell from the repository root

```powershell
./Lean/Verify.ps1 -Packages '/path/to/.lake/packages' -BuildRoot './build-check'
```

See the [archived clean check of 142 modules](Checks/243682b/README.md), including per-file hashes and printed axioms. The source checker compiles local imports in dependency order in a fresh directory, records source hashes and checks for proof escapes. The files include explicit axiom reports. Inspect the hypotheses of each theorem. A successful build checks the statements as written.

The principal geometric results are [Winter.flag_inequality and Winter.flag_equality_iff](Lean/WinterTheorem.lean). For any finite spanning presentation of a real Euclidean polytope, the bound holds, and equality holds exactly when every affine function on a nonempty exposed face with values in $[0,1]$ extends to an affine function with the same bounds on the whole polytope. The flag count is the cardinality of the type of maximal chains of these faces. Redundant generators are permitted. Moreover [Winter.HannerFace.equality](Lean/WinterHannerFace.lean) proves sufficiency for affine copies of nonempty faces of Hanner polytopes, allowing a different ambient dimension. [Winter.reduction](Lean/WinterReduction.lean) reduces a possible failure of necessity to two facet configurations. [Winter.extension_iff_hannerFace](Lean/WinterClassification.lean) now eliminates both possibilities. [Winter.conjecture_3_ii](Lean/WinterClassification.lean) proves the equivalence for full-dimensional finite hulls, counting maximal chains of all nonempty convex extreme subsets. [WinterAllFaces](Lean/WinterAllFaces.lean) proves that this equals the exposed-face count. The [verification inventory](Manuscripts/Verification.md) gives dependencies and conventions.

These research drafts and Lean developments were prepared with AI assistance. Scope and attribution are provisional. No journal endorsement or external review is implied.

## Copyright

Copyright © 2026 Zichen Huang. All rights reserved. This repository is made publicly available for academic reading, peer review, and independent verification only. No open-source license is granted for redistribution, modification, or commercial use without prior written permission from the author (except where an archival release on Zenodo explicitly specifies a separate license for that archived version).
