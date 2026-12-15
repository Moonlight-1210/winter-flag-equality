import NumericalFamilyStates
import NumericalFamilyRetract
import NumericalRankIsometry

/-!
A uniform statement for all five-row systems respecting the core and
the two designated cube rows. The numerical indices refer to the
entire continuous affine space on a compact convex set.
-/
noncomputable section
open Set MeasureTheory
namespace Winter.Numerical.Five.Family
open MeanGraph States
open Threshold (edge edge_nonempty edgeMap)
set_option backward.isDefEq.respectTransparency false
local instance interval_compact (p : unitInterval) : CompactSpace (Iic p) :=
  isCompact_iff_compactSpace.mp isClosed_Iic.isCompact
local instance interval_measurable (p : unitInterval) : MeasurableSpace (edge p) := borel _
local instance interval_borel (p : unitInterval) : BorelSpace (edge p) := ⟨rfl⟩

theorem affine_retraction {s : Rows} (H : Good s) (p : unitInterval) (hp : p < 1) :
    AffineRetract (embed s) (face s p) ↔ Retracts s p := by
  obtain ⟨e,he⟩ := has_unit H
  have h1 : restrict s p e = 1 := by
    apply (restrict_iff _ _ _ _).mpr
    have h (i) : embed s e i = 1 := by rw [he,ContinuousMap.one_apply]
    exact ⟨fun i => h (.inr i),fun j t => h (.inl (j,t))⟩
  rw [face,retract_iff_lift (restriction s p) (edge_nonempty _) he (onto H p hp),h1]
  constructor
  · rintro ⟨T,ht,hT,hu⟩
    refine ⟨T,ht,fun y => (restrict_iff _ _ _ _).mp (hT y),?_⟩
    intro j t
    rw [hu]
    change embed s e (.inl (j,t)) = 1
    rw [he,ContinuousMap.one_apply]
  rintro ⟨T,ht,hT,hu⟩
  refine ⟨T,ht,fun y => (restrict_iff _ _ _ _).mpr (hT y),?_⟩
  apply (embed s).injective
  rw [he]
  ext x
  rcases x with ⟨j,t⟩|i
  · exact hu j t
  exact (hT 1).1 i

structure Profile (s : Rows) (r t : ℝ) : Prop where
  realized : Realizes (embed s) r
  rank_one : rankOneIndex (A (embed s)) = t
  finite_retracts : FiniteRetracts (embed s)
  exposed_faces : ∀ p, IsExposed ℝ (K (embed s)) (face s p)
  probabilities : ∀ p, p < 1 → Bauer (embed s) (edgeMap p) (edge p)
  dimensions : ∀ p, 0 < p → ¬ FiniteDimensional ℝ (vectorSpan ℝ (face s p))
  nested_faces : ∀ p q, q < 1 → (face s p ⊆ face s q ↔ p ≤ q)
  contracts : ∀ p : unitInterval, p < 1 → (AffineRetract (embed s) (face s p) ↔ (p:ℝ) < 1/400008)
  costs : ∀ p : unitInterval, p < 1 → ∀ k : ℝ,
    (IndividualLift (embed s) (edge p) k ↔ 1 ≤ k ∧ 50000/50001 + (p:ℝ) < (1-p)*k) ∧
    (LinearLift (embed s) (edge p) k ↔ 1 ≤ k ∧ 50000/50001 + (p:ℝ) < (1-p)*k)
  large_costs : ∀ k : ℝ, ∃ p : unitInterval, 0 < p ∧ p < 1 ∧
    ∃ f : faceA (embed s) (edge p), ‖f‖ ≤ 1 ∧ ∀ g : A (embed s), OnHull g f → k < ‖g‖

theorem profile {s : Rows} (H : Good s) :
    Profile s (index (Space s)) (rankOneIndex (Space s)) := by
  obtain ⟨e,he⟩ := has_unit H
  obtain ⟨L,_⟩ := whole_equiv he
  refine ⟨realization_at H,rank_one_isometry L,finite_retracts H,exposed H,
    probability_simplex H,infinite H,nested H,?_,exact_costs H,unbounded H⟩
  intro p hp
  exact (affine_retraction H p hp).trans (retracts_iff H p hp)

theorem realization {s : Rows} (H : Good s) {r t : ℝ}
    (hi : index (Space s) = r) (hr : rankOneIndex (Space s) = t) :
    Profile s r t := by
  rw [← hi,← hr]
  exact profile H

theorem attained_square {s : Rows} (H : Good s) {r : ℝ} (w : AttainedSquare (Space s) r) :
    AttainedSquare (A (embed s)) r := by
  obtain ⟨e,he⟩ := has_unit H
  obtain ⟨L,_⟩ := whole_equiv he
  exact w.transport L

#print axioms profile
#print axioms realization
#print axioms attained_square
end Winter.Numerical.Five.Family
