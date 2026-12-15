import WinterDisjointStates

/-! Dual norm additivity for functionals that are nonnegative and
disjoint on the generating facet slacks. -/
noncomputable section
open scoped Classical
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S : Finset L}

theorem unit_bound (v : A.Space S) (hv : ‖v‖ ≤ 1) {i} (hi : i ∈ S) :
    |A.ev S i v| ≤ 1 := by
  rw [ev_apply,at_mem hi,← Real.norm_eq_abs]
  exact (norm_le_pi_norm v.val ⟨i,hi⟩).trans hv

theorem positive_dual_bound (hr : A.Reached S) (hs : 1 < S.card)
    (p : StrongDual ℝ (A.Space S)) (hp : ∀ F, A.MaxFace F S → 0 ≤ p (A.axis S F))
    (v : A.Space S) (hv : ‖v‖ ≤ 1) : |p v| ≤ p (A.unitVec S) := by
  have lo := positive_eval hr hs p hp (A.unitVec S + v) (by
    intro i hi
    rw [map_add,ev_apply,A.at_unit hi]
    linarith [(abs_le.mp (unit_bound v hv hi)).1])
  have hi := positive_eval hr hs p hp (A.unitVec S - v) (by
    intro i hi
    rw [map_sub,ev_apply,A.at_unit hi]
    exact sub_nonneg.mpr (abs_le.mp (unit_bound v hv hi)).2)
  rw [map_add] at lo
  rw [map_sub] at hi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem disjoint_norm (hr : A.Reached S) (hs : 1 < S.card)
    (p q : StrongDual ℝ (A.Space S))
    (hp : ∀ F, A.MaxFace F S → 0 ≤ p (A.axis S F))
    (hq : ∀ F, A.MaxFace F S → 0 ≤ q (A.axis S F))
    (hd : ∀ F, A.MaxFace F S → p (A.axis S F) = 0 ∨ q (A.axis S F) = 0) :
    ‖p-q‖ = p (A.unitVec S) + q (A.unitVec S) := by
  have hu : ‖(0 : A.Space S)‖ ≤ 1 := by simp
  apply le_antisymm
  · have h1 := (abs_nonneg _).trans (positive_dual_bound hr hs p hp _ hu)
    have h2 := (abs_nonneg _).trans (positive_dual_bound hr hs q hq _ hu)
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (add_nonneg h1 h2)
    intro v hv
    rw [Real.norm_eq_abs,sub_apply]
    exact (abs_sub _ _).trans (add_le_add (positive_dual_bound hr hs p hp v hv.le)
      (positive_dual_bound hr hs q hq v hv.le))
  obtain ⟨u,hb,e,f⟩ := separate_slacks hr hs p.toLinearMap q.toLinearMap hd
  change p u = p (A.unitVec S) at e
  change q u = 0 at f
  let v := (2:ℝ) • u - A.unitVec S
  have hv : ‖v‖ ≤ 1 := by
    change ‖v.val‖ ≤ 1
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [← at_mem i.property,Real.norm_eq_abs,abs_le]
    unfold v
    rw [map_sub,map_smul,smul_eq_mul,A.at_unit i.property]
    constructor <;> linarith [(hb _ i.property).1,(hb _ i.property).2]
  have he : (p-q) v = p (A.unitVec S) + q (A.unitVec S) := by
    unfold v
    rw [sub_apply,map_sub,map_sub,map_smul,map_smul,smul_eq_mul,
      smul_eq_mul,e,f]
    ring
  rw [← he]
  exact (le_abs_self _).trans (((p-q).le_opNorm v).trans
    (mul_le_of_le_one_right (norm_nonneg _) hv))

#print axioms disjoint_norm
end Winter.Cloud
