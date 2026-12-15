# Equality in Winter's flag inequality and affine extension on polytopes

[Read the manuscript](WinterEquality.pdf) · [Download the single-file LaTeX source](WinterEquality.tex) · [Lean reference version](https://github.com/Moonlight-1210/winter-flag-equality/tree/cd16445000019e49a53b9ba05654f9c98b67c2fc/Lean)

**Research draft for review, 15 December 2026.** This is an unsigned working version. No submission or peer review is implied. The mathematical arguments can be read independently of the formal development.

[Winter's Conjecture 3](https://arxiv.org/pdf/2610.09990#page=2) asks when his upper bound is an equality. Theorem 1.1 identifies equality with extension of bounded affine functions from every face and with being an affine copy of a nonempty Hanner face. Corollary 1.2 treats central symmetry. Theorem 1.4 adds an incidence criterion and a uniform absolute deficit on two-level polytopes outside the class.

## Reading guide

| Pages | Purpose |
|---|---|
| 1–4 | Main results, one trapezoid, relation to earlier work and methodology |
| 4–8 | Projection to a facet, flag recursion, extreme effects and two levels |
| 8–11 | The inductive structure and the two squares in the polar |
| 11–14 | Dimension of a mixed slice, comparison of widths, matching opposite facets |
| 14–18 | The exceptional two-part join and the two orientations |
| 18–20 | Two slack rows, cap volume, propagation and an exact trapezoid computation |
| 21 | Hyperlinked statement map and references |

## Reproduction

All references and the vector figure are in the TeX source. A tested command is

~~~sh
tectonic WinterEquality.tex
~~~

The review PDF was prepared with Tectonic 0.17.0 and a TeX bundle containing AMS classes, TikZ and Latin Modern fonts. Compilation needs access to those packages or a populated cache. The source and PDF in this directory belong together. A new build can differ in PDF metadata.

The Lean results cited in the table on page 21 are present in the [clean check](../Checks/cd16445/README.md) with [axiom reports](../Checks/cd16445/axioms.txt) and [source hashes](../Checks/cd16445/sha256.txt). For definitions see [the audit](../Manuscripts/DefAudit.md). The classification uses geometric alternatives to some of the formal intermediate lemmas. The additional marked-simplex results at later commits are independent of the paper.

For a fresh Lean check use the toolchain, mathlib revision and built sibling dependencies specified in the [build record](../Checks/cd16445/README.md). From the pinned checkout run

~~~powershell
./Lean/Verify.ps1 -Packages '/path/to/.lake/packages' -BuildRoot './build-check'
~~~

The [priority audit](../Manuscripts/PriorityAudit.md) separates the previously published and preprinted ingredients from the claims investigated here. It does not certify priority. In particular, the computation in Lemma 2.1 is attributed to Lian and Xue. Proposition 2.2 treats the images of restriction maps.
