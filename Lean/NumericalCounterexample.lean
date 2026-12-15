import NumericalActive
import NumericalPlane
import NumericalSequence
import NumericalImproved

/-! A graph norm with three simultaneous constraints for which the
numerical index is strictly below one half. The lower bound uses tests
on all finite sequence entries, the upper bound only the limit. -/
noncomputable section
namespace Winter.Numerical
open SeqGraph

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y]
    {I : Type} [Fintype I] (q : I → StrongDual ℝ Y) (s : Y →L[ℝ] Y)

def transfer : SeqGraph q →L[ℝ] SeqGraph q := (C q).comp (s.comp (L q))

omit [Nontrivial Y] in
theorem transfer_norm {r : ℝ} (hr : r ≤ 1)
    (hb : ∀ {y : Y}, ‖y‖ ≤ 1 → ‖s y‖ ≤ r)
    (hv : ∀ {y : Y}, ‖y‖ ≤ 1 → ∀ i, |q i (s y)| ≤ 1)
    (hw : ∃ y : Y, ‖y‖ ≤ 1 ∧ (∀ i, |q i y| ≤ 1) ∧ ∃ j, |q j (s y)| = 1) :
    ‖transfer q s‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro x hx
    have hy := (norm_L_le q x).trans (((norming q _ _).mp hx.le).1)
    apply (norming q _ _).mpr
    change ‖R q (C q (s (L q x)))‖ ≤ 1 ∧ _
    rw [R_C]
    exact ⟨(hb hy).trans hr,hv hy⟩
  obtain ⟨y,hy,hq,j,hj⟩ := hw
  have hcy : ‖C q y‖ ≤ 1 := (norming q _ _).mpr ⟨by rwa [R_C],hq⟩
  have hh := ((norming q _ _).mp ((transfer q s).le_opNorm (C q y))).2 j
  change |q j (s y)| ≤ _ at hh
  exact hj.symm.trans_le (hh.trans (mul_le_of_le_one_right (norm_nonneg _) hcy))

omit [Nontrivial Y] in
theorem transfer_radius {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ {y : Y}, ‖y‖ ≤ 1 → ‖s y‖ ≤ r)
    (ha : ∀ i y, ‖y‖ ≤ 1 → (∀ j, |q j y| ≤ 1) → |q i y| = 1 → |q i (s y)| ≤ r) :
    radius (transfer q s) ≤ r := by
  apply radius_le_active (norming q) hr
  · intro x hx
    change ‖R q (C q (s (L q x)))‖ ≤ r
    rw [R_C]
    exact hb ((norm_L_le q x).trans (((norming q _ _).mp hx).1))
  intro i x hx he
  obtain ⟨hr',hq⟩ := (norming q _ _).mp hx
  exact ha i (L q x) ((norm_L_le q x).trans hr') hq he

theorem transfer_interval {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hY : BallFaces Y)
    (hc : ∀ w : I → ℝ, (∀ i, |w i| ≤ 1) → ∃ y : Y, ‖y‖ ≤ 1 ∧ ∀ i, q i y = w i)
    (hb : ∀ {y : Y}, ‖y‖ ≤ 1 → ‖s y‖ ≤ r)
    (hv : ∀ {y : Y}, ‖y‖ ≤ 1 → ∀ i, |q i (s y)| ≤ 1)
    (ha : ∀ i y, ‖y‖ ≤ 1 → (∀ j, |q j y| ≤ 1) → |q i y| = 1 → |q i (s y)| ≤ r)
    (hw : ∃ y : Y, ‖y‖ ≤ 1 ∧ (∀ i, |q i y| ≤ 1) ∧ ∃ j, |q j (s y)| = 1) :
    9/20 ≤ index (SeqGraph q) ∧ index (SeqGraph q) ≤ r := by
  obtain ⟨J,f,_,hf,hn,hh⟩ := hY
  refine ⟨simultaneous_index_improved (norming q) (cube q hc) (base q f hf hn hh),?_⟩
  exact (index_le _ (transfer_norm q s hr' hb hv hw)).trans (transfer_radius q s hr hb ha)

#print axioms transfer_interval
end

namespace Plane

theorem norm_one_witness :
    ∃ y : Y, ‖y‖ ≤ 1 ∧ (∀ i, |q i y| ≤ 1) ∧ ∃ j, |q j (rot y)| = 1 := by
  refine ⟨pt 1 0 0,by rw [norm_pt]; norm_num,?_,0,?_⟩
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      norm_num [q0,q1,q2]
  rw [rot_pt,q0]
  norm_num

theorem example_interval : 9/20 ≤ index (SeqGraph q) ∧ index (SeqGraph q) ≤ 12/25 :=
  transfer_interval q rot (by norm_num) (by norm_num) cube_faces.diamond.diamond
    cube_image rot_base rot_image active norm_one_witness

/-- This is an actual real Banach space satisfying all three hypotheses,
with numerical index below one half. -/
theorem counterexample :
    Nonempty (CompleteSpace (SeqGraph q)) ∧
    Norming (R q) (Q q) ∧ CubeApprox (Q q) ∧
    (∀ T : SeqGraph q →L[ℝ] SeqGraph q, ‖(R q).comp T‖ ≤ radius T) ∧
    index (SeqGraph q) < 1/2 := by
  obtain ⟨J,f,_,hf,hn,hh⟩ := cube_faces.diamond.diamond
  exact ⟨⟨inferInstance⟩,norming q,cube q cube_image,base q f hf hn hh,
    example_interval.2.trans_lt (by norm_num)⟩

#print axioms example_interval
#print axioms counterexample
end Plane
end Winter.Numerical
