import WinterBound
import WinterFlags

/-! The full-dimensional geometric theorem. Here Flag is Mathlib's
type of maximal chains and all objects in the statements are geometric. -/
noncomputable section
open scoped Classical Pointwise RealInnerProductSpace
open Set Module MeasureTheory
namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S : Finset E}

def flagCount (K : Set E) := Nat.card (Flag (ExposedFace K))

/-- The flag inequality for the hull of any full-dimensional finite set. -/
theorem flag_inequality (hs : affineSpan ℝ (S : Set E) = ⊤) :
    W (convexHull ℝ (S : Set E)) ≤ flagCount (convexHull ℝ (S : Set E)) := by
  rw [flagCount,← flags_eq_card S (generators_nonempty hs)]
  exact winter_bound hs

/-- A geometric equality characterization. The right side quantifies over
affine functions on the intrinsic affine spans of nonempty exposed faces. -/
theorem flag_equality_iff (hs : affineSpan ℝ (S : Set E) = ⊤) :
    W (convexHull ℝ (S : Set E)) = flagCount (convexHull ℝ (S : Set E)) ↔
      ExtendsEffects (convexHull ℝ (S : Set E)) := by
  rw [flagCount,← flags_eq_card S (generators_nonempty hs)]
  exact winter_equality hs

theorem flag_strict_iff (hs : affineSpan ℝ (S : Set E) = ⊤) :
    W (convexHull ℝ (S : Set E)) < flagCount (convexHull ℝ (S : Set E)) ↔
      ¬ ExtendsEffects (convexHull ℝ (S : Set E)) := by
  rw [← flag_equality_iff hs]
  exact (flag_inequality hs).lt_iff_ne

#print axioms flag_inequality
#print axioms flag_equality_iff
#print axioms flag_strict_iff
end Winter
