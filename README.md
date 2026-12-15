# Winter's flag inequality and affine extension

**Research in progress, 15 December 2026.** This repository contains an unrefereed candidate proof and a growing Lean 4 development. It does not claim a fully formalized classification or establish priority.

The question is [Martin Winter, Conjecture 3(ii), page 2](https://arxiv.org/pdf/2610.09990). For a real polytope of dimension $d$, does equality in
$$
(d!)^2 |P| |(P-P)^\circ| \leq \mathcal F(P)
$$
characterize the nonempty faces of Hanner polytopes up to affine equivalence?

## Reading order

* [Revised proof](Manuscripts/WinterRevision.md) develops the restriction-image formula, a symmetric induction using polar squares, a two-block obstruction and the two orientations.
* [Original classification draft](Manuscripts/WinterComplete.md) and its companion notes [mahler](Manuscripts/mahler.md), [Hanner](Manuscripts/Hanner.md), [AffineExtension](Manuscripts/AffineExtension.md) and [Noncentral](Manuscripts/Noncentral.md) preserve the earlier approach. Their status comments refer to that earlier stage.
* [Product-slice audit](Manuscripts/AuditMixed.md) and [two-block audit](Manuscripts/AuditDouble.md) include checks of weakenings and additional arguments.
* [Stable-set defect](Manuscripts/StableGap.md) gives a proposed sharp positive gap for graphs. [Numerical index](Manuscripts/NumericalIndex.md) gives an exact formula for a class of real function spaces with finite interpolation.
* [Literature and scope](Manuscripts/Search.md) distinguishes the statements of related public results.

## Formal verification

The Lean source uses **Lean 4.33.1** and [mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Given built packages, run in PowerShell from the repository root

```powershell
./Lean/Verify.ps1 -Packages '/path/to/.lake/packages' -BuildRoot './build-check'
```

The source checker compiles local imports in dependency order in a fresh directory, records source hashes and checks for proof escapes. The files include explicit axiom reports. Inspect the hypotheses of each theorem. A successful build checks the statements as written.

The principal modules are WinterCloud and WinterFrame for affine vertex values, WinterShadow and WinterRecursion for projection volumes, WinterChart for quotient coordinates, WinterChains for recursion with a volume calibration, WinterDouble for the two-block obstruction, and WinterSigns, WinterPolar and WinterSlices for geometric steps. The full geometric induction, closure of the Hanner class and identification of the flag count with maximal chains still need a unified proof.

These research drafts and Lean developments were prepared with AI assistance. Scope and attribution are provisional. No journal endorsement or external review is implied.
