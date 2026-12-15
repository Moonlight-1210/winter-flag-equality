import NumericalPlateau

/-!
A single square-zero operator of rank one attains the numerical index.
Varying one coefficient gives an interval of exact indices in a family
of mean graphs with unital strict interpolation.
-/
noncomputable section
open Set WithLp MeasureTheory Module
namespace Winter.Numerical.Five.Square
set_option backward.isDefEq.respectTransparency false

def Valid (A : ℝ) : Prop := 100001/100000 ≤ A ∧ A ≤ 2057/1000

def B (A : ℝ) := min A (147/100)
def slope (i : Fin 5) : ℝ := if i = 1 then 389/500 else if i = 2 then -389/500 else 0
def rate (A : ℝ) (i : Fin 5) :=
  if i = 0 then A else if i = 1 ∨ i = 2 then B A else 0

def obs (A : ℝ) (i : Fin 5) : StrongDual ℝ (Y × Y) :=
  { toFun := fun y => slope i * y.1.fst + rate A i * y.1.snd.fst +
      (100001/100000 * y.1.snd.snd i) - (1/100000 * y.2.snd.snd i)
    map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,add_fst,add_snd,Pi.add_apply]; ring
    map_smul' := by
      intro c x
      simp only [Prod.smul_fst,Prod.smul_snd,smul_fst,smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      ring
    cont := by fun_prop }

theorem obs_apply (A : ℝ) (i) (y : Y × Y) :
    obs A i y = slope i * y.1.fst + rate A i * y.1.snd.fst +
      (100001/100000 * weight i y.1) - (1/100000 * weight i y.2) := rfl

def k (A : ℝ) := (A+1/100000)⁻¹

abbrev Space (A : ℝ) := MeanGraph U D (obs A)

variable {A : ℝ}

theorem Valid.pos (h : Valid A) : 0 < A := by linarith [h.1]

theorem Valid.kpos (h : Valid A) : 0 < k A := by unfold k; have := h.pos; positivity

theorem Valid.kle (h : Valid A) : k A ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [h.1])

theorem Valid.kmin (h : Valid A) : 100000/205701 ≤ k A := by
  unfold k
  rw [← one_div,le_div_iff₀ (by linarith [h.1])]
  linarith [h.2]

theorem bounds (h : Valid A) (i) :
    |slope i| ≤ 389/500 ∧ 0 ≤ rate A i ∧ rate A i ≤ A ∧
      (i ≠ 0 → rate A i ≤ 147/100) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [slope,rate,B,Fin.ext_iff] <;> linarith [h.1]

theorem obs_norm (h : Valid A) (i) : ‖obs A i‖ ≤ A+1/100000 := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith [h.1])
  intro y hy
  have h₁ := (_root_.norm_fst_le y).trans_eq hy
  have h₂ := (_root_.norm_snd_le y).trans_eq hy
  have hw₁ : |weight i y.1| ≤ ‖y.1.snd.snd‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm y.1.snd.snd i
  have hw₂ := (weight_le i y.2).trans h₂
  have hsum : |y.1.fst| + |y.1.snd.fst| + ‖y.1.snd.snd‖ ≤ 1 :=
    (norm_pt _ _ _).symm.le.trans h₁
  obtain ⟨ha,hb,hb',_⟩ := bounds h i
  rw [Real.norm_eq_abs,obs_apply]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    have ht := mul_le_mul_of_nonneg_left hsum h.pos.le
    rw [mul_one,mul_add,mul_add] at ht
    apply le_trans _ ht
    apply add_le_add
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_right (ha.trans (by linarith [h.1])) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hb' (abs_nonneg _))
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 100001/100000)]
    exact mul_le_mul h.1 hw₁ (abs_nonneg _) h.pos.le
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/100000)]
  exact mul_le_of_le_one_right (by norm_num) hw₂

theorem unit_budget (y : Y × Y) (hy : ‖y‖ ≤ 1) (i) :
    |y.1.fst| + |y.1.snd.fst| + |weight i y.1| ≤ 1 ∧ |weight i y.2| ≤ 1 := by
  refine ⟨?_,(weight_le _ _).trans ((_root_.norm_snd_le _).trans hy)⟩
  have hw : |weight i y.1| ≤ ‖y.1.snd.snd‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm y.1.snd.snd i
  exact (add_le_add le_rfl hw).trans ((norm_pt _ _ _).symm.le.trans ((_root_.norm_fst_le y).trans hy))

/-- Saturating an observation bounds the first input scalar. -/
theorem active_test (h : Valid A) (i) (y : Y × Y) (hy : ‖y‖ ≤ 1)
    (hq : ∀ j, |obs A j y| ≤ 1) (he : |obs A i y| = 1) :
    |y.1.fst| * (rate A i + if i = 0 then 1/100000 else 0) ≤ 1 := by
  let a := y.1.fst
  let b := y.1.snd.fst
  have hm (j) := unit_budget y hy j
  have h₀ : |a|+|b| ≤ 1 := by
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hm 0).1
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hs := bounds h i
  have hd : 1 ≤ |slope i| * |a| + rate A i* |b| +
      100001/100000* |weight i y.1| + 1/100000* |weight i y.2| := by
    apply he.symm.le.trans
    rw [obs_apply]
    apply (abs_sub _ _).trans
    apply add_le_add
    · apply (abs_add_le _ _).trans
      apply add_le_add
      · apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul,abs_of_nonneg hs.2.1]
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 100001/100000)]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/100000)]
  by_cases hi : i = 0
  · subst i
    simp only [show slope 0 = 0 from rfl,abs_zero,zero_mul,zero_add,show rate A 0 = A from rfl,
      if_true] at hd ⊢
    apply (mul_le_mul_of_nonneg_left (show A+1/100000 ≤ 205701/100000 by linarith [h.2]) ha).trans
    by_cases hl : A ≤ 147/100
    · linarith [(hm 0).1,(hm 0).2,mul_le_mul_of_nonneg_right hl hb]
    have hp := abs_le.mp (hq 1)
    have hn := abs_le.mp (hq 2)
    rw [obs_apply,show slope 1 = 389/500 from rfl,show rate A 1 = B A from rfl,
      B,min_eq_right (le_of_not_ge hl)] at hp
    rw [obs_apply,show slope 2 = -389/500 from rfl,show rate A 2 = B A from rfl,
      B,min_eq_right (le_of_not_ge hl)] at hn
    have h₁ : -|weight 1 y.1| ≤ weight 1 y.1 ∧ weight 1 y.1 ≤ |weight 1 y.1| := abs_le.mp le_rfl
    have h₂ : -|weight 2 y.1| ≤ weight 2 y.1 ∧ weight 2 y.1 ≤ |weight 2 y.1| := abs_le.mp le_rfl
    have h₃ := abs_le.mp (hm 1).2
    have h₄ := abs_le.mp (hm 2).2
    have h₅ := (hm 1).1
    have h₆ := (hm 2).1
    have h₇ := (hm 0).1
    have h₈ := (hm 0).2
    have h₉ := mul_le_mul_of_nonneg_right h.2 hb
    change |a|+|b|+_ ≤ 1 at h₅ h₆ h₇
    change |a| * _ ≤ 1
    unfold a b at *
    rcases le_total 0 y.1.fst with h|h <;>
      rcases le_total 0 y.1.snd.fst with k|k
    all_goals
      first | rw [abs_of_nonneg h] at * | rw [abs_of_nonpos h] at *
      first | rw [abs_of_nonneg k] at * | rw [abs_of_nonpos k] at *
      linarith
  rw [if_neg hi,add_zero]
  have hk := mul_le_mul_of_nonneg_right (hs.2.2.2 hi) hb
  have hv := mul_le_mul_of_nonneg_right hs.1 ha
  apply (mul_le_mul_of_nonneg_left (hs.2.2.2 hi) ha).trans
  linarith [(hm i).1,(hm i).2]

def delta (i : Fin 5) : ℝ := if i = 0 then 1 else 0

def out : Y × Y := (pt 0 1 0,core (-delta))

theorem out_le : ‖out‖ ≤ 1 := by
  rw [out,Prod.norm_def,max_le_iff,core_norm,norm_neg]
  refine ⟨by norm_num [norm_pt],?_⟩
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  unfold delta
  split <;> norm_num

theorem out_apply (A : ℝ) (i) :
    obs A i out = rate A i + if i = 0 then 1/100000 else 0 := by
  rw [obs_apply]
  change slope i*0 + rate A i*1 + 100001/100000*0 - 1/100000 * (-delta i) = _
  unfold delta
  split <;> ring

def alpha : StrongDual ℝ (Y × Y) :=
  { toFun := fun y => y.1.fst
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl
    cont := by fun_prop }

open MeanGraph

theorem alpha_norm (A : ℝ) : ‖alpha.comp (L U D (obs A))‖ = 1 := by
  let f := alpha.comp (L U D (obs A))
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro x hx
    let y := L U D (obs A) x
    have hy := (norm_L_le U D (obs A) _).trans (((norming U D (obs A) _ _).mp hx.le).1)
    change ‖y.1.fst‖ ≤ 1
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (unit_budget y hy 0).1)
  let y : Y × Y := (pt 1 0 0,0)
  have hy : ‖C U D (obs A) y‖ ≤ 1 := by
    apply (norming U D (obs A) _ _).mpr
    refine ⟨?_,fun i => ?_⟩
    · rw [R_C]
      norm_num [y,Prod.norm_def,norm_pt]
    change |slope i * 1 + rate A i * 0 + 100001/100000 * 0 - 1/100000 * 0| ≤ 1
    unfold slope
    split_ifs <;> norm_num
  have hh := (f.le_opNorm (C U D (obs A) y)).trans (mul_le_of_le_one_right (norm_nonneg _) hy)
  change ‖(1:ℝ)‖ ≤ _ at hh
  rw [norm_one] at hh
  exact hh

def g (A : ℝ) : Space A := k A • C U D (obs A) out

theorem g_obs (h : Valid A) (i) :
    |Q U D (obs A) i (g A)| = k A * (rate A i + if i = 0 then 1/100000 else 0) := by
  rw [g,map_smul,smul_eq_mul,abs_mul,abs_of_pos h.kpos,Q_apply,LC,out_apply]
  have h' := (bounds h i).2.1
  rw [abs_of_nonneg (by split <;> linarith)]

theorem g_base (h : Valid A) : ‖R U D (obs A) (g A)‖ ≤ k A := by
  rw [g,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos h.kpos,R_C]
  exact mul_le_of_le_one_right h.kpos.le out_le

theorem g_norm (h : Valid A) : ‖g A‖ = 1 := by
  have hn := norming U D (obs A)
  have he : k A * (A+1/100000) = 1 := inv_mul_cancel₀ (by linarith [h.1])
  apply le_antisymm
  · apply (hn _ _).mpr
    refine ⟨(g_base h).trans h.kle,fun i => ?_⟩
    rw [g_obs h]
    apply le_trans _ he.le
    apply mul_le_mul_of_nonneg_left _ h.kpos.le
    split <;> linarith [(bounds h i).2.2.1]
  have hh := ((hn _ _).mp (le_refl ‖g A‖)).2 0
  rw [g_obs h,show rate A 0 = A from rfl,if_pos rfl,he] at hh
  exact hh

theorem square_zero (h : Valid A) :
    ∃ T : Space A →L[ℝ] Space A, ‖T‖ = 1 ∧ finrank ℝ (LinearMap.range T.toLinearMap) = 1 ∧
      (∀ x, T (T x) = 0) ∧ radius T ≤ k A := by
  let f := alpha.comp (L U D (obs A))
  let T := f.smulRight (g A)
  have hf : ‖f‖ = 1 := alpha_norm _
  have hg := g_norm h
  refine ⟨T,?_,?_,?_,?_⟩
  · rw [show T = f.smulRight (g A) from rfl,ContinuousLinearMap.norm_smulRight_apply,hf,hg,one_mul]
  · have hfn : f ≠ 0 := by
      intro he
      have hu : ‖f‖ ≤ 0 := by
        apply f.opNorm_le_bound le_rfl
        intro x
        rw [he]
        change ‖(0:ℝ)‖ ≤ 0 * ‖x‖
        simp
      linarith
    have hgn : g A ≠ 0 := norm_ne_zero_iff.mp (hg.trans_ne one_ne_zero)
    unfold T
    rw [ContinuousLinearMap.range_smulRight_apply hfn,finrank_span_singleton hgn]
  · intro x
    have hz : f (g A) = 0 := by
      rw [g,map_smul]
      change k A • (0:ℝ) = _
      rw [smul_zero]
    unfold T
    rw [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smulRight_apply,map_smul,hz,
      smul_zero,zero_smul]
  have hn := norming U D (obs A)
  apply radius_le_active hn h.kpos.le
  · intro x hx
    unfold T
    rw [ContinuousLinearMap.smulRight_apply,map_smul,norm_smul]
    have hfx : ‖f x‖ ≤ 1 := (f.le_opNorm x).trans (by rw [hf,one_mul]; exact hx)
    exact (mul_le_of_le_one_left (norm_nonneg _) hfx).trans (g_base h)
  intro i x hx hi
  obtain ⟨hb,hq⟩ := (hn _ _).mp hx
  have hh := active_test h i (L U D (obs A) x)
    ((norm_L_le U D (obs A) x).trans hb) hq hi
  unfold T
  rw [ContinuousLinearMap.smulRight_apply,map_smul,smul_eq_mul,abs_mul,g_obs h,mul_left_comm]
  exact mul_le_of_le_one_right h.kpos.le hh

theorem exact_indices (h : Valid A) : index (Space A) = k A ∧ rankOneIndex (Space A) = k A ∧
    ∃ T : Space A →L[ℝ] Space A, ‖T‖ = 1 ∧ finrank ℝ (LinearMap.range T.toLinearMap) = 1 ∧
      (∀ x, T (T x) = 0) ∧ radius T = k A := by
  have hlo : k A ≤ index (Space A) :=
    lower_of_rows U D (obs A) (A+1/100000) (by linarith [h.1]) (obs_norm h)
  obtain ⟨T,ht,hr,hz,hv⟩ := square_zero h
  have he := le_antisymm (index_le T ht) (hv.trans hlo)
  have hm : radius T ∈ rankOneTests (Space A) := ⟨T,ht,hr,rfl⟩
  have hl : index (Space A) ≤ rankOneIndex (Space A) := by
    refine le_csInf ⟨_,hm⟩ ?_
    rintro _ ⟨S,hs,_,rfl⟩
    exact index_le _ hs
  have hu : rankOneIndex (Space A) ≤ radius T := by
    refine csInf_le ⟨0,?_⟩ hm
    rintro _ ⟨S,_,_,rfl⟩
    exact radius_nonneg S
  exact ⟨he.trans (le_antisymm hv (hlo.trans he.le)),le_antisymm (hu.trans hv) (hlo.trans hl),
    T,ht,hr,hz,le_antisymm hv (hlo.trans he.le)⟩

theorem amplifier (A : ℝ) (v : Fin 5 → ℝ) (i : Fin 5) :
    obs A i (amplify v) = v i := by
  let w := (50000/50001:ℝ) • v
  change slope i * 0 + rate A i * 0 + 100001/100000*w i - 1/100000 * (-w i) = _
  simp only [w,Pi.smul_apply,smul_eq_mul]
  ring

theorem cube (A : ℝ) : StrictCube (obs A) := by
  intro w hw
  have hwn : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (by simpa only [Real.norm_eq_abs] using hw)
  refine ⟨amplify w,?_,amplifier A w⟩
  exact (amplify.le_opNorm _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hwn).trans_lt
    (amplify_bound.trans_lt (by norm_num)))

theorem unital (A : ℝ) : Unital U D (obs A) := by
  apply MeanGraph.unital _ _ _ (core 1,core 1)
  · rw [Prod.norm_def,max_self,core_norm]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => by simp)
  · exact D_core 1
  intro i
  change slope i*0 + rate A i*0 + 100001/100000*1 - 1/100000*1 = 1
  ring

theorem strict (A : ℝ) : StrictData U D (obs A) := MeanGraph.strict U D _ (cube A)

def param (r : ℝ) := r⁻¹-1/100000

theorem inverse {r : ℝ} (hl : 100000/205701 ≤ r) (hu : r ≤ 50000/50001) :
    Valid (param r) ∧ k (param r) = r := by
  have hp : 0 < r := (by norm_num : (0:ℝ) < 100000/205701).trans_le hl
  unfold Valid k param
  rw [sub_add_cancel,inv_inv]
  refine ⟨⟨?_,?_⟩,rfl⟩
  · rw [le_sub_iff_add_le,← one_div,le_div_iff₀ hp]
    linarith
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hp]
  linarith

theorem square_range {r : ℝ} (hl : 100000/205701 ≤ r) (hu : r ≤ 50000/50001) :
    index (Space (param r)) = r ∧ rankOneIndex (Space (param r)) = r ∧
      ∃ T : Space (param r) →L[ℝ] Space (param r), ‖T‖ = 1 ∧
        finrank ℝ (LinearMap.range T.toLinearMap) = 1 ∧ (∀ x, T (T x) = 0) ∧ radius T = r := by
  obtain ⟨h,he⟩ := inverse hl hu
  simpa only [he] using exact_indices h

theorem below_half :
    index (Space (2057/1000)) = 100000/205701 ∧
    rankOneIndex (Space (2057/1000)) = 100000/205701 ∧
    rankOneIndex (Space (2057/1000)) < 1/2 := by
  obtain ⟨h,h',_⟩ := exact_indices (A := 2057/1000) (by norm_num [Valid])
  rw [h,h']
  norm_num [k]

#print axioms obs_norm
#print axioms active_test
#print axioms exact_indices
#print axioms unital
#print axioms strict
#print axioms square_range
#print axioms below_half
end Winter.Numerical.Five.Square
