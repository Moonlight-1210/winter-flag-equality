# Combined import check, 15 December 2026

[Combined.lean](Combined.lean) imports 277 local modules in one Lean 4.33.1 process. The [output](axioms.txt) of its fourteen explicit axiom queries contains only propext, Classical.choice and Quot.sound. This checks that the separately produced modules load together. It reuses 241 compiled modules from [0f4efa4](../0f4efa4/README.md) and 36 locally compiled modules. For the classification and its dependencies see the [clean build](../243682b/README.md).

For independent verification run the repository's Lean/Verify.ps1 in a fresh build directory, then run Lean on Combined.lean with the generated module directory and the same mathlib dependencies on LEAN_PATH. The combined import itself does not rebuild proofs from source.
