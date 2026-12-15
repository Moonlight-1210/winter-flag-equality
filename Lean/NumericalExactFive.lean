import NumericalPlateau

/-!
The maximum norm of an observation gives the exact index for both
the sequence model and the perturbed mean model. For the latter use
an additional cube coordinate in the second mean vector.
-/
noncomputable section
open WithLp Set MeasureTheory
namespace Winter.Numerical.Five
set_option backward.isDefEq.respectTransparency false

def exactK : ℝ := 700000/1475007

def axis (i : Fin 5) : ℝ := if i = 0 then 1 else 0

theorem norm_axis : ‖axis‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  unfold axis
  split <;> norm_num

def corrected (a b : ℝ) : Y × Y :=
  (pt 0 (exactK*a) ((exactK*b) • signs),
   core ((exactK*b) • signs - (exactK*a) • axis))

def improved : Y × Y →L[ℝ] Y × Y :=
  { toFun := fun y => corrected y.1.fst y.1.snd.fst
    map_add' := by
      intro x y
      apply Prod.ext <;> apply WithLp.ofLp_injective <;> apply Prod.ext
      · simp [corrected,pt]
      · apply WithLp.ofLp_injective
        simp [corrected,pt,mul_add,add_smul]
      · simp [corrected,core,pt]
      · apply WithLp.ofLp_injective
        simp [corrected,core,pt,mul_add,add_smul,sub_add_sub_comm]
    map_smul' := by
      intro c x
      apply Prod.ext <;> apply WithLp.ofLp_injective <;> apply Prod.ext
      · simp [corrected,pt]
      · apply WithLp.ofLp_injective
        simp [corrected,pt,smul_smul,mul_left_comm]
      · simp [corrected,core,pt]
      · apply WithLp.ofLp_injective
        simp [corrected,core,pt,smul_sub,smul_smul,mul_left_comm]
    cont := by unfold corrected core pt; fun_prop }

theorem improved_base (y : Y × Y) (hy : ‖y‖ ≤ 1) : ‖improved y‖ ≤ exactK := by
  let a := y.1.fst
  let b := y.1.snd.fst
  let w := y.1.snd.snd
  have h : ‖pt a b w‖ ≤ 1 := (_root_.norm_fst_le y).trans hy
  rw [norm_pt] at h
  have hs : ‖(exactK*b) • signs‖ = exactK * |b| := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,norm_signs,mul_one,abs_of_pos (by norm_num [exactK])]
  have ht : ‖(exactK*a) • axis‖ ≤ exactK * |a| := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num [exactK])]
    exact mul_le_of_le_one_right (by unfold exactK; positivity) norm_axis
  change ‖corrected a b‖ ≤ _
  unfold corrected
  rw [Prod.norm_def,norm_pt,core_norm,max_le_iff,hs,abs_zero,zero_add,abs_mul,
    abs_of_pos (by norm_num [exactK])]
  have hk : exactK * (|a|+|b|) ≤ exactK := mul_le_of_le_one_right (by norm_num [exactK])
    (by linarith [norm_nonneg w])
  constructor
  · linarith
  apply (norm_sub_le _ _).trans
  rw [hs]
  linarith

theorem observed_zero (a b : ℝ) : adjust 1 0 (corrected a b) = a := by
  rw [adjust_one]
  change q 0 (pt 0 (exactK*a) ((exactK*b) • signs)) +
    1/100000 * (((exactK*b) • signs) 0 -
      ((exactK*b) • signs - (exactK*a) • axis) 0) = _
  rw [q0]
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,signs0,axis,if_true,exactK]
  ring

theorem observed_other {i} (hi : i ≠ 0) (a b : ℝ) (w : Fin 5 → ℝ) :
    adjust 1 i (corrected a b) = (exactK * (59/28)) * q i (shift (pt a b w)) := by
  rw [adjust_one]
  change q i (pt 0 (exactK*a) ((exactK*b) • signs)) +
    1/100000 * (((exactK*b) • signs) i -
      ((exactK*b) • signs - (exactK*a) • axis) i) = _
  have he : (exactK*b) • signs - (exactK*a) • axis = fun j =>
      exactK*b*signs j - exactK*a*axis j := rfl
  rw [he]
  have hz : axis i = 0 := if_neg hi
  simp only [hz,Pi.smul_apply,smul_eq_mul,mul_zero,sub_zero,sub_self,mul_zero,add_zero]
  have hh : pt 0 (exactK*a) ((exactK*b) • signs) =
      (exactK * (59/28)) • shift (pt a b w) := by
    rw [shift_pt]
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp [pt]
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp [pt]
      ring
    simp [pt,smul_smul]
    congr 1
    ring
  rw [hh,map_smul,smul_eq_mul]

theorem robust_zero (a b : ℝ) (w : Fin 5 → ℝ) (hx : ‖pt a b w‖ ≤ 1)
    (hq : ∀ i, |q i (pt a b w)| ≤ 1 + 1/50000)
    (he : 1 - 1/50000 ≤ |q 0 (pt a b w)|) : |a| ≤ exactK := by
  rw [norm_pt] at hx
  have ha := abs_le.mp (le_refl |a|)
  have hb := abs_le.mp (le_refl |b|)
  have hc (j) : -‖w‖ ≤ w j ∧ w j ≤ ‖w‖ :=
    abs_le.mp (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w j)
  have hp := abs_le.mp (hq 1)
  have hn := abs_le.mp (hq 2)
  rw [q1] at hp
  rw [q2] at hn
  rw [q0,le_abs] at he
  rw [abs_le,exactK]
  rcases he with he|he <;> constructor <;> linarith [hc 0,hc 1,hc 2]

theorem improved_image (y : Y × Y) (hy : ‖y‖ ≤ 1) (i) : |adjust 1 i (improved y)| ≤ 1 := by
  let a := y.1.fst
  let b := y.1.snd.fst
  let w := y.1.snd.snd
  have h : ‖pt a b w‖ ≤ 1 := (_root_.norm_fst_le y).trans hy
  change |adjust 1 i (corrected a b)| ≤ _
  by_cases hi : i = 0
  · rw [hi,observed_zero]
    rw [norm_pt] at h
    linarith [norm_nonneg w,abs_nonneg b]
  rw [observed_other hi a b w,abs_mul,abs_of_pos (by norm_num [exactK])]
  exact (mul_le_of_le_one_right (by norm_num [exactK]) (shift_image h i)).trans (by norm_num [exactK])

theorem improved_active (i) (y : Y × Y) (hy : ‖y‖ ≤ 1) (hq : ∀ j, |adjust 1 j y| ≤ 1)
    (he : |adjust 1 i y| = 1) : |adjust 1 i (improved y)| ≤ exactK := by
  let a := y.1.fst
  let b := y.1.snd.fst
  let w := y.1.snd.snd
  have h : ‖pt a b w‖ ≤ 1 := (_root_.norm_fst_le y).trans hy
  have hm (j) : |q j y.1| ≤ 1 + 1/50000 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (hq j),abs_le.mp (adjust_error y hy j)]
  have hv : 1 - 1/50000 ≤ |q i y.1| := by
    have hh := abs_sub (adjust 1 i y - q i y.1) (-(q i y.1))
    rw [abs_neg,sub_neg_eq_add,sub_add_cancel,he] at hh
    linarith [adjust_error y hy i]
  change |adjust 1 i (corrected a b)| ≤ _
  by_cases hi : i = 0
  · subst i
    rw [observed_zero]
    exact robust_zero _ _ _ h hm hv
  rw [observed_other hi a b w,abs_mul,abs_of_pos (by norm_num [exactK])]
  exact (mul_le_mul_of_nonneg_left (robust_active _ _ h hm hv)
    (by norm_num [exactK])).trans_eq (by ring)

theorem improved_witness :
    ∃ y : Y × Y, ‖y‖ ≤ 1 ∧ (∀ i, |adjust 1 i y| ≤ 1) ∧ ∃ j, |adjust 1 j (improved y)| = 1 := by
  let y := pt 1 0 0
  refine ⟨(y,y),?_,?_,0,?_⟩
  · rw [Prod.norm_def,max_self]
    norm_num [y,norm_pt]
  · intro i
    rw [adjust_diag]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [y,q0,q1,q2,q3,q4]
  change |adjust 1 0 (corrected 1 0)| = _
  rw [observed_zero,abs_one]

theorem exact_index_one : index (Example 1) = 700000/1475007 := by
  apply le_antisymm
  · exact MeanGraph.upper U D (adjust 1) improved (r := exactK) (by norm_num [exactK])
      (by norm_num [exactK]) improved_base improved_image improved_active improved_witness
  have h := MeanGraph.lower_of_rows U D (adjust 1) (rowBound 1 0) (rowBound_one _ _)
    (fun i => (rowBound_norm zero_le_one i).trans (rowBound_max zero_le_one i))
  norm_num [rowBound,bCoeff] at h
  exact h

theorem q_bound (i : Fin 5) (x : Y) : |q i x| ≤ 59/28 * ‖x‖ := by
  let a := x.fst
  let b := x.snd.fst
  let w := x.snd.snd
  change |q i (pt a b w)| ≤ 59/28 * ‖pt a b w‖
  have ha := abs_le.mp (le_refl |a|)
  have hb := abs_le.mp (le_refl |b|)
  have hw : -‖w‖ ≤ w i ∧ w i ≤ ‖w‖ :=
    abs_le.mp (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w i)
  rw [norm_pt,abs_le]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    simp only [q0,q1,q2,q3,q4] <;> constructor <;> linarith [norm_nonneg w]

theorem sequence_exact : index (SeqGraph q) = 28/59 := by
  refine le_antisymm index_interval.2 (lower_index ?_)
  intro T ht
  have hbound : ‖T‖ ≤ 59/28 * radius T := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg (by norm_num) (radius_nonneg _))
    intro x hx
    have hv : ‖SeqGraph.R q (T x)‖ ≤ radius T := by
      have h := ((SeqGraph.R q).comp T).le_opNorm x
      rw [hx,mul_one] at h
      exact h.trans (five_constraints.2.2.2.1 T)
    apply (SeqGraph.norming q _ _).mpr
    refine ⟨by linarith [radius_nonneg T],?_⟩
    intro i
    rw [SeqGraph.Q_apply]
    exact (q_bound _ _).trans (mul_le_mul_of_nonneg_left
      ((SeqGraph.norm_L_le q _).trans hv) (by norm_num))
  linarith

theorem improved_nilpotent : ∃ T : Example 1 →L[ℝ] Example 1,
    ‖T‖ = 1 ∧ radius T = index (Example 1) ∧ ∀ x, T (T (T x)) = 0 := by
  let L := MeanGraph.L U D (adjust 1)
  let R := MeanGraph.R U D (adjust 1)
  let C := MeanGraph.C U D (adjust 1)
  let T := MeanGraph.transfer U D (adjust 1) improved
  have hn := MeanGraph.norming U D (adjust 1)
  have ht : ‖T‖ = 1 := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
      intro x hx
      have hy := (MeanGraph.norm_L_le U D (adjust 1) x).trans ((hn _ _).mp hx.le).1
      apply (hn _ _).mpr
      refine ⟨?_,improved_image _ hy⟩
      change ‖R (C (improved (L x)))‖ ≤ 1
      unfold R C
      rw [MeanGraph.R_C]
      exact (improved_base _ hy).trans (by norm_num [exactK])
    obtain ⟨y,hy,hq,j,hj⟩ := improved_witness
    have hcy : ‖C y‖ ≤ 1 := (hn _ _).mpr ⟨by unfold C; rwa [MeanGraph.R_C],hq⟩
    have hh := ((hn _ _).mp (T.le_opNorm (C y))).2 j
    change |adjust 1 j (improved y)| ≤ _ at hh
    exact hj.symm.trans_le (hh.trans (mul_le_of_le_one_right (norm_nonneg _) hcy))
  refine ⟨T,ht,le_antisymm ?_ (index_le _ ht),?_⟩
  · rw [exact_index_one]
    apply radius_le_active hn (by norm_num)
    · intro x hx
      change ‖R (C (improved (L x)))‖ ≤ _
      unfold R C
      rw [MeanGraph.R_C]
      exact improved_base _ ((MeanGraph.norm_L_le U D (adjust 1) x).trans ((hn _ _).mp hx).1)
    intro i x hx he
    obtain ⟨hr,hq⟩ := (hn _ _).mp hx
    exact improved_active i (L x) ((MeanGraph.norm_L_le U D (adjust 1) x).trans hr) hq he
  intro x
  change C (corrected 0 (exactK*0)) = 0
  have hz : corrected 0 (exactK*0) = 0 := by simp [corrected,core,pt]
  rw [hz,map_zero]

#print axioms sequence_exact
#print axioms exact_index_one
#print axioms improved_nilpotent
end Winter.Numerical.Five
