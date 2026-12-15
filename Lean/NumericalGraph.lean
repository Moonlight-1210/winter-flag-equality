import NumericalBall
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
An exact numerical-index criterion for a scalar graph norm. The upper
bound uses an elementary refinement about norming functionals over an
inactive scalar constraint. No measure representation is required.
-/
noncomputable section
open Set Module
namespace Winter.Numerical
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def rankOneTests (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set ℝ :=
  {r | ∃ T : X →L[ℝ] X, ‖T‖ = 1 ∧ finrank ℝ (LinearMap.range T.toLinearMap) = 1 ∧
    r = radius T}

def rankOneIndex (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  sInf (rankOneTests X)

variable {R : X →L[ℝ] Y} {q w : StrongDual ℝ X} {f : StrongDual ℝ Y} {d : ℝ}
    (hnorm : ∀ x : X, ‖x‖ = max ‖R x‖ |q x|)

include hnorm

/-- Every norming functional over a point not saturating the scalar
constraint is controlled by the original seminorm on the whole space. -/
theorem inactive_bound {x : X} {φ : StrongDual ℝ X}
    (hx : ‖x‖ = 1) (hφ : ‖φ‖ = 1) (he : φ x = 1) (hi : |q x| < 1)
    (g : X) : |φ g| ≤ ‖R g‖ := by
  have hRx : ‖R x‖ ≤ 1 := (le_max_left _ _).trans_eq ((hnorm x).symm.trans hx)
  have hu (v : X) : φ v ≤ ‖R v‖ := by
    let t := (1-|q x|)/(|q v|+1)
    have ht : 0 < t := div_pos (sub_pos.mpr hi) (by positivity)
    have hq : |q (x + t • v)| ≤ 1 := by
      rw [map_add,map_smul,smul_eq_mul]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos ht]
      have hh : t * (|q v|+1) = 1-|q x| :=
        div_mul_cancel₀ _ (by positivity)
      linarith
    have hr : ‖R (x + t • v)‖ ≤ 1+t*‖R v‖ := by
      rw [map_add,map_smul]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      exact add_le_add hRx le_rfl
    have hh : φ (x + t • v) ≤ 1+t*‖R v‖ := by
      apply (le_abs_self _).trans
      rw [← Real.norm_eq_abs]
      apply (φ.le_opNorm _).trans
      rw [hφ,one_mul,hnorm]
      exact max_le hr (hq.trans (le_add_of_nonneg_right (by positivity)))
    rw [map_add,map_smul,smul_eq_mul,he] at hh
    exact (mul_le_mul_iff_right₀ ht).mp (le_of_add_le_add_left hh)
  refine abs_le.mpr ⟨?_,hu g⟩
  have hh := hu (-g)
  rw [map_neg,map_neg,norm_neg] at hh
  linarith

variable (hw : ‖w‖ = 1) (hgap : ∀ x : X, ‖x‖ ≤ 1 → |w x| + d*|q x| ≤ 1)

include hw hgap in
theorem rank_one_radius {g : X} (hg : ‖g‖ = 1) :
    radius (w.smulRight g) ≤ max ‖R g‖ (1-d) := by
  apply Real.sSup_le _ ((norm_nonneg _).trans (le_max_left _ _))
  rintro _ ⟨x,φ,hx,hφ,he,rfl⟩
  rw [ContinuousLinearMap.smulRight_apply,map_smul,smul_eq_mul,abs_mul]
  have hq : |q x| ≤ 1 := (le_max_right _ _).trans_eq ((hnorm x).symm.trans hx)
  rcases hq.eq_or_lt with hi|hi
  · have hu : |φ g| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (φ.le_opNorm g).trans_eq (by rw [hφ,hg,one_mul])
    have hh := hgap x hx.le
    rw [hi,mul_one] at hh
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans
      ((le_sub_iff_add_le.mpr hh).trans (le_max_right _ _))
  have hu : |w x| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (w.le_opNorm x).trans_eq (by rw [hw,hx,one_mul])
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans
    ((inactive_bound hnorm hx hφ he hi g).trans (le_max_left _ _))

variable (hsurj : Function.Surjective R) (hf : ‖f‖ = 1)
    (hd : 0 < d) (hd' : d < 1) (hgraph : ∀ x, f (R x) = d * q x)

include hsurj hf hd hd' hgraph

theorem approximate_axis {b : ℝ} (hb : d < b) :
    ∃ g : X, ‖g‖ = 1 ∧ ‖R g‖ < b := by
  let a := min b 1
  have ha : d < a := lt_min hb hd'
  have ha' := hd.trans ha
  obtain ⟨z,hz,hz'⟩ := near_norm f hf (d/a) ((div_lt_one ha').mpr ha)
  obtain ⟨y,rfl⟩ := hsurj z
  rw [hgraph] at hz'
  have hq : 1/a < q y := (mul_lt_mul_iff_right₀ hd).mp (by
    rw [← mul_div_assoc,mul_one]; exact hz')
  have hp : 0 < q y := lt_trans (by positivity) hq
  have hinv : (q y)⁻¹ < a := by
    rw [← one_div,div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ ha').mp hq
  have hn : ‖R ((q y)⁻¹ • y)‖ < a := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact (mul_le_of_le_one_right (by positivity) hz).trans_lt hinv
  refine ⟨(q y)⁻¹ • y,?_,hn.trans_le (min_le_left _ _)⟩
  rw [hnorm,map_smul q,smul_eq_mul,inv_mul_cancel₀ hp.ne',abs_one,
    max_eq_right (hn.le.trans (min_le_right _ _))]

include hw hgap

theorem small_rank_one {b : ℝ} (hb : max d (1-d) < b) :
    ∃ r ∈ rankOneTests X, r < b := by
  obtain ⟨g,hg,hr⟩ := approximate_axis hnorm hsurj hf hd hd' hgraph
    ((le_max_left _ _).trans_lt hb)
  have hw' : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have hg' : g ≠ 0 := norm_ne_zero_iff.mp (hg.trans_ne one_ne_zero)
  refine ⟨_,⟨w.smulRight g,?_,?_,rfl⟩,?_⟩
  · rw [ContinuousLinearMap.norm_smulRight_apply,hw,hg,one_mul]
  · rw [ContinuousLinearMap.range_smulRight_apply hw',finrank_span_singleton hg']
  exact (rank_one_radius hnorm hw hgap hg).trans_lt
    (max_lt hr ((le_max_right _ _).trans_lt hb))

/-- Exact index, with the same answer if only rank-one operators are
allowed. The conditions concern the original normed spaces and their
continuous linear maps, with no compactness or dimension assumption. -/
theorem graph_index_exact [Nontrivial X]
    (hbase : ∀ T : X →L[ℝ] X, ‖R.comp T‖ ≤ radius T) :
    index X = max d (1-d) ∧ rankOneIndex X = max d (1-d) := by
  have hlo := graph_index hnorm hsurj hf hd hd' hgraph hbase
  have hex : ∀ b : ℝ, max d (1-d) < b → ∃ r ∈ rankOneTests X, r < b :=
    fun _ hb => small_rank_one hnorm hw hgap hsurj hf hd hd' hgraph hb
  obtain ⟨r,hr,_⟩ := hex _ (lt_add_one _)
  have hm : index X ≤ rankOneIndex X := by
    refine le_csInf ⟨r,hr⟩ ?_
    rintro _ ⟨T,hT,_,rfl⟩
    exact index_le T hT
  have hup : rankOneIndex X ≤ max d (1-d) := by
    apply le_of_forall_gt
    intro b hb
    obtain ⟨r,hr,hr'⟩ := hex b hb
    refine (csInf_le ?_ hr).trans_lt hr'
    refine ⟨0,?_⟩
    rintro _ ⟨T,_,_,rfl⟩
    exact radius_nonneg T
  exact ⟨le_antisymm (hm.trans hup) hlo,le_antisymm hup (hlo.trans hm)⟩

#print axioms inactive_bound
#print axioms rank_one_radius
#print axioms small_rank_one
#print axioms graph_index_exact
end Winter.Numerical



