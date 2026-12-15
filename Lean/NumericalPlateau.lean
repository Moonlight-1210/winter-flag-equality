import NumericalBudget
import NumericalThresholdFive

/-!
On a substantial initial interval the numerical index has an explicit
formula with a plateau followed by a strictly decreasing part. The
same rank-one formula holds, with a minimizing operator.
-/
noncomputable section
open MeasureTheory WithLp
namespace Winter.Numerical.Five
set_option backward.isDefEq.respectTransparency false

def aCoeff (i : Fin 5) : ℝ :=
  if i = 0 then 0 else if i = 1 then 29/40 else if i = 2 then -29/40
  else if i = 3 then 14/15 else -14/15
def bCoeff (i : Fin 5) : ℝ :=
  if i = 0 then 59/28 else if i = 1 ∨ i = 2 then 58/33 else 15/11

theorem coeff_bounds (i) : |aCoeff i| ≤ bCoeff i ∧ bCoeff i ≤ bCoeff 0 := by
  fin_cases i <;> norm_num [aCoeff,bCoeff,Fin.ext_iff]

def rowBound (s : ℝ) (i : Fin 5) : ℝ :=
  max (100001/100000) (s * bCoeff i) + 1/100000

theorem rowBound_one (s : ℝ) (i) : 1 ≤ rowBound s i := by
  unfold rowBound
  linarith [le_max_left (100001/100000:ℝ) (s * bCoeff i)]

theorem rowBound_max {s : ℝ} (hs : 0 ≤ s) (i) : rowBound s i ≤ rowBound s 0 := by
  apply add_le_add_left
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_left (coeff_bounds i).2 hs)

theorem row_formula (s : ℝ) (i) (y : Y × Y) :
    adjust s i y =
      (s * aCoeff i * y.1.fst + s * bCoeff i * y.1.snd.fst) +
      (100001/100000 * weight i y.1) - 1/100000 * weight i y.2 := by
  rw [adjust_apply]
  change weight i y.1 + s * ((aCoeff i * y.1.fst +
    bCoeff i * y.1.snd.fst + weight i y.1) - weight i y.1) +
    1/100000 * (weight i y.1 - weight i y.2) = _
  ring

theorem rowBound_norm {s : ℝ} (hs : 0 ≤ s) (i) : ‖adjust s i‖ ≤ rowBound s i := by
  let b := max (100001/100000) (s * bCoeff i)
  have hbl : 100001/100000 ≤ b := le_max_left _ _
  have hbr : s * bCoeff i ≤ b := le_max_right _ _
  have hbp : 0 ≤ b := by linarith
  have ha : |s * aCoeff i| ≤ b := by
    rw [abs_mul,abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left (coeff_bounds i).1 hs).trans hbr
  have hb : |s * bCoeff i| ≤ b := by
    rw [abs_of_nonneg (mul_nonneg hs ((abs_nonneg _).trans (coeff_bounds i).1))]
    exact hbr
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (zero_le_one.trans (rowBound_one s i))
  intro y hy
  have hy₁ := (_root_.norm_fst_le y).trans_eq hy
  have hy₂ := (_root_.norm_snd_le y).trans_eq hy
  have hw₁ : |weight i y.1| ≤ ‖y.1.snd.snd‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm y.1.snd.snd i
  have hw₂ := (weight_le i y.2).trans hy₂
  have hsum : |y.1.fst| + |y.1.snd.fst| + ‖y.1.snd.snd‖ ≤ 1 :=
    (norm_pt _ _ _).symm.le.trans hy₁
  rw [Real.norm_eq_abs,row_formula]
  apply (abs_sub _ _).trans
  change _ ≤ b + 1/100000
  apply add_le_add
  · apply (abs_add_le _ _).trans
    have ht := mul_le_mul_of_nonneg_left hsum hbp
    rw [mul_one,mul_add,mul_add] at ht
    apply le_trans _ ht
    apply add_le_add
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul (s * bCoeff i)]
      exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 100001/100000)]
    exact mul_le_mul hbl hw₁ (abs_nonneg _) hbp
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/100000)]
  exact mul_le_of_le_one_right (by norm_num) hw₂

theorem rowBound_witness (s : ℝ) :
    ∃ y : Y × Y, ‖y‖ ≤ 1 ∧ ∃ i, |adjust s i y| = rowBound s 0 := by
  let v : Fin 5 → ℝ := 1
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by simp [v])
  rcases le_total (s * bCoeff 0) (100001/100000) with h|h
  · refine ⟨(core v,core (-v)),?_,0,?_⟩
    · rw [Prod.norm_def,core_norm,core_norm,norm_neg,max_self]
      exact hv
    rw [adjust_apply,q_core,weight_core,weight_core,rowBound,max_eq_left h]
    norm_num [v]
  refine ⟨(pt 0 1 0,core (-v)),?_,0,?_⟩
  · rw [Prod.norm_def,core_norm,norm_neg,max_le_iff]
    exact ⟨by norm_num [norm_pt],hv⟩
  rw [row_formula,rowBound,max_eq_right h,weight_core]
  have he : weight 0 (pt 0 1 0) = 0 := rfl
  rw [he]
  simp only [pt,toLp_fst,toLp_snd,Pi.neg_apply,v,Pi.one_apply]
  rw [abs_of_nonneg (by linarith)]
  ring

/-- Largest parameter for which the excess sum is at most one. -/
def cutoff : ℝ := (4 - 7/100000) / (59/28 + 2*(58/33))

theorem rowBound_cost {s : ℝ} (hs : s ≤ cutoff) :
    ∑ i, (rowBound s i - 1) ≤ 1 := by
  unfold cutoff at hs
  rw [sum5]
  unfold rowBound
  rw [show bCoeff 0 = 59/28 from rfl,show bCoeff 1 = 58/33 from rfl,
      show bCoeff 2 = 58/33 from rfl,show bCoeff 3 = 15/11 from rfl,show bCoeff 4 = 15/11 from rfl]
  simp only [max_def]
  split_ifs <;> linarith

theorem initial_exact {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ cutoff) :
    let c := (max (100001/100000:ℝ) (s * (59/28)) + 1/100000)⁻¹
    index (Example s) = c ∧ rankOneIndex (Example s) = c ∧ c ∈ rankOneTests (Example s) :=
  MeanGraph.budget_exact U D (adjust s) (rowBound s) (rowBound s 0) (rowBound_one s 0)
    (rowBound_one s) (rowBound_max h₀) (rowBound_norm h₀) (rowBound_cost h₁)
    (rowBound_witness s)

theorem plateau {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 28/59 * (100001/100000)) :
    index (Example s) = 50000/50001 ∧ rankOneIndex (Example s) = 50000/50001 ∧
      50000/50001 ∈ rankOneTests (Example s) := by
  have h := initial_exact hs (hs'.trans (by norm_num [cutoff]))
  dsimp only at h
  rw [max_eq_left (by linarith : s * (59/28) ≤ 100001/100000)] at h
  norm_num at h ⊢
  exact h

/-- An explicit inverse for the nonconstant part of the formula.
Every listed index is realized by a minimizing rank-one operator. -/
theorem parameter_of_index {r : ℝ}
    (hl : (cutoff * (59/28) + 1/100000)⁻¹ ≤ r) (hu : r ≤ 50000/50001) :
    let s := 28/59 * (r⁻¹ - 1/100000)
    s ∈ Set.Icc (0:ℝ) cutoff ∧ index (Example s) = r ∧
      rankOneIndex (Example s) = r ∧ r ∈ rankOneTests (Example s) := by
  have hp : 0 < r := lt_of_lt_of_le (by norm_num [cutoff]) hl
  have hr : 50001/50000 ≤ r⁻¹ := by
    rw [← one_div,le_div_iff₀ hp]
    linarith
  have hr' : r⁻¹ ≤ cutoff * (59/28) + 1/100000 := by
    rw [inv_le_iff_one_le_mul₀ hp,mul_comm]
    rw [inv_le_iff_one_le_mul₀ (by norm_num [cutoff])] at hl
    exact hl
  let s : ℝ := 28/59 * (r⁻¹ - 1/100000)
  have hs : 0 ≤ s := by unfold s; linarith
  have hs' : s ≤ cutoff := by unfold s; linarith
  refine ⟨⟨hs,hs'⟩,?_⟩
  have h := initial_exact hs hs'
  dsimp only at h
  have he : s * (59/28) = r⁻¹ - 1/100000 := by unfold s; ring
  rw [max_eq_right (show 100001/100000 ≤ s * (59/28) by linarith),
    he,sub_add_cancel,inv_inv] at h
  exact h

#print axioms rowBound_norm
#print axioms rowBound_witness
#print axioms rowBound_cost
#print axioms initial_exact
#print axioms plateau
#print axioms parameter_of_index
end Winter.Numerical.Five
