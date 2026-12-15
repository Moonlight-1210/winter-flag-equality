import NumericalRay
import NumericalCompression

/-!
Rank-one separation in two real Banach spaces. The lower bound uses
only collinearity of the first three observed outputs. All estimates
allow the perturbation of the second mean block.
-/
noncomputable section
open Set Module
namespace Winter.Numerical.Five
set_option backward.isDefEq.respectTransparency false

def pattern (b : Bool) (i : Fin 5) : ℝ :=
  if i = 0 then 1 else if i = 1 ∨ i = 2 then (if b then 1 else -1) else -1

def rayVector (b : Bool) : Y := pt 0 1 ((1/5:ℝ) • pattern b)

theorem pattern_bound (b : Bool) : ‖pattern b‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  unfold pattern
  split_ifs <;> norm_num

theorem rayVector_bound (b : Bool) : ‖rayVector b‖ ≤ 6/5 := by
  rw [rayVector,norm_pt,norm_smul,Real.norm_eq_abs,abs_zero,abs_one,
    abs_of_pos (by norm_num : (0:ℝ) < 1/5)]
  linarith [pattern_bound b]

theorem rayVector_rows (b : Bool) (i) : q i (rayVector b) = ray b i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    cases b <;> norm_num [rayVector,ray,q0,q1,q2,q3,q4,pattern,Fin.ext_iff]

theorem rayVector_sub :
    rayVector false - rayVector true =
      (1/5:ℝ) • core (pattern false) - (1/5:ℝ) • core (pattern true) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · simp [rayVector,core,pt]
  apply WithLp.ofLp_injective
  simp [rayVector,core,pt]

/-- A nearly norming output has a large zeroth coordinate. -/
theorem only_zero (y : Y) (hy : ‖y‖ ≤ 239/500) (i : Fin 5) (hi : i ≠ 0) :
    |q i y| ≤ 9/10 := by
  let a := y.fst
  let b := y.snd.fst
  let w := y.snd.snd
  change ‖pt a b w‖ ≤ _ at hy
  change |q i (pt a b w)| ≤ _
  have ha := abs_le.mp (le_refl |a|)
  have hb := abs_le.mp (le_refl |b|)
  have hw : -‖w‖ ≤ w i ∧ w i ≤ ‖w‖ :=
    abs_le.mp (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w i)
  rw [norm_pt] at hy
  rw [abs_le]
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl <;>
    simp only [q1,q2,q3,q4] <;> constructor <;> linarith [norm_nonneg w]

theorem near_pair (y : Y) (hy : ‖y‖ ≤ 239/500) (h : 499/500 ≤ |q 0 y|)
    (i) (hi : near i) : 102/125 ≤ |q i y| := by
  let a := y.fst
  let b := y.snd.fst
  let w := y.snd.snd
  change ‖pt a b w‖ ≤ _ at hy
  change 499/500 ≤ |q 0 (pt a b w)| at h
  change _ ≤ |q i (pt a b w)|
  have ha := abs_le.mp (le_refl |a|)
  have hb := abs_le.mp (le_refl |b|)
  have hw (j : Fin 5) : -‖w‖ ≤ w j ∧ w j ≤ ‖w‖ :=
    abs_le.mp (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w j)
  have hw' := hw i
  rw [norm_pt] at hy
  rw [q0,le_abs] at h
  rw [le_abs]
  rcases hi with rfl|rfl <;> simp only [q1,q2] <;>
    rcases h with h|h
  · left; linarith [hw 0]
  · right; linarith [hw 0]
  · left; linarith [hw 0]
  right
  linarith [hw 0]

section Abstract
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : E →L[ℝ] F} {Q : Fin 5 → StrongDual ℝ E}

/-- A two-dimensional obstruction already appears in three rows. -/
def Collinear (Q : Fin 5 → StrongDual ℝ E) (T : E →L[ℝ] E) : Prop :=
  ∀ i, near i → ∀ x y, Q 0 (T x) * Q i (T y) = Q 0 (T y) * Q i (T x)

theorem collinear_of_rank_one (Q : Fin 5 → StrongDual ℝ E) (T : E →L[ℝ] E)
    (ht : finrank ℝ (LinearMap.range T.toLinearMap) = 1) : Collinear Q T := by
  obtain ⟨u,hu⟩ := MeanGraph.rankTest_of_one ht rfl
  intro i _ x y
  obtain ⟨a,ha⟩ := hu x
  obtain ⟨b,hb⟩ := hu y
  rw [← ha,← hb,map_smul,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

theorem ray_obstruction (hn : Norming R Q)
    (C : Y →L[ℝ] E) (hC : ∀ y, ‖R (C y)‖ ≤ ‖y‖) (hC' : ∀ y i, Q i (C y) = q i y)
    (f : StrongDual ℝ E)
    (h0 : ∀ z, ‖z‖ ≤ 1 → |Q 0 z| = 1 → |f z| ≤ 239/500)
    (h1 : ∀ i, near i → ∀ z, ‖z‖ ≤ 1 → |Q i z| = 1 → |f z| ≤ 59/100)
    (x : E) (hx : ‖x‖ < 1) (hfx : 999/1000 < |f x|) : False := by
  let g (b) := C (rayVector b)
  refine ray_conflict hn f g (fun b => (hC _).trans (rayVector_bound b))
    (fun b i => (hC' _ _).trans (rayVector_rows b i)) ?_ h0 h1 x hx hfx
  have hv (b) : |f (C (core (pattern b)))| ≤ 239/500 := by
    apply h0
    · apply (hn _ _).mpr
      refine ⟨(hC _).trans ?_,fun i => ?_⟩
      · rw [core_norm]
        exact pattern_bound b
      rw [hC',q_core,← Real.norm_eq_abs]
      exact (norm_le_pi_norm (pattern b) i).trans (pattern_bound b)
    rw [hC',q_core]
    exact abs_one
  unfold g
  rw [← map_sub,← map_sub,rayVector_sub,map_sub,map_smul,map_smul,map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,abs_le]
  constructor <;> linarith [abs_le.mp (hv true),abs_le.mp (hv false)]

theorem collinear_radius (hn : Norming R Q)
    (C : Y →L[ℝ] E) (hC : ∀ y, ‖R (C y)‖ ≤ ‖y‖) (hC' : ∀ y i, Q i (C y) = q i y)
    (L : E →L[ℝ] Y) (hL : ∀ x, ‖L x‖ ≤ ‖R x‖)
    (hL' : ∀ x, ‖R x‖ ≤ 1 → ∀ i, |Q i x - q i (L x)| ≤ 1/50000)
    (T : E →L[ℝ] E) (ht : ‖T‖ = 1) (hb : ‖R.comp T‖ ≤ radius T)
    (hc : Collinear Q T) : 239/500 < radius T := by
  by_contra! hr
  obtain ⟨x,hx,hx'⟩ := T.exists_lt_apply_of_lt_opNorm
    (r := 999/1000) (by rw [ht]; norm_num)
  have hv : ‖R (T x)‖ ≤ 239/500 := ((R.comp T).le_opNorm x).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hx.le).trans (hb.trans hr))
  have hy := (hL (T x)).trans hv
  have he := hL' (T x) (hv.trans (by norm_num))
  have hx₀ : 999/1000 < |Q 0 (T x)| := by
    by_contra! h
    apply hx'.not_ge
    apply (hn _ _).mpr
    refine ⟨hv.trans (by norm_num),fun i => ?_⟩
    by_cases hi : i = 0
    · exact hi ▸ h
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (he i),abs_le.mp (only_zero _ hy i hi)]
  have hq₀ : 499/500 ≤ |q 0 (L (T x))| := by
    linarith [he 0,abs_sub (Q 0 (T x)) (q 0 (L (T x))),
      show |Q 0 (T x)| ≤ |Q 0 (T x) - q 0 (L (T x))| + |q 0 (L (T x))| by
        simpa using abs_add_le (Q 0 (T x) - q 0 (L (T x))) (q 0 (L (T x)))]
  have hqi (i) (hi : near i) : 163/200 ≤ |Q i (T x)| := by
    have hh := abs_sub (Q i (T x)) (Q i (T x) - q i (L (T x)))
    rw [sub_sub_cancel] at hh
    linarith [he i,near_pair _ hy hq₀ i hi]
  have hQ (i) : ‖Q i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro y hy
    rw [Real.norm_eq_abs]
    exact ((hn _ _).mp hy.le).2 i
  have hh (i) (z : E) (hz : ‖z‖ ≤ 1) (hh : |Q i z| = 1) :
      |Q i (T z)| ≤ 239/500 := (saturated_bound T (hQ i) ⟨hz,hh⟩).trans hr
  refine ray_obstruction hn C hC hC' ((Q 0).comp T) (hh 0) ?_ x hx hx₀
  intro i hi z hz he'
  have hk : |Q 0 (T x)| ≤ 1 := ((hn _ _).mp
    ((T.le_opNorm x).trans (by rw [ht,one_mul]; exact hx.le : ‖T‖*‖x‖ ≤ 1))).2 0
  have hmul : |Q 0 (T z)| * (163/200) ≤ 239/500 := by
    apply (mul_le_mul_of_nonneg_left (hqi i hi) (abs_nonneg _)).trans
    rw [← abs_mul,hc i hi z x,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hk).trans (hh i z hz he')
  change |Q 0 (T z)| ≤ _
  linarith

end Abstract

theorem mean_collinear_radius (T : Example 1 →L[ℝ] Example 1) (ht : ‖T‖ = 1)
    (hc : Collinear (MeanGraph.Q U D (adjust 1)) T) : 239/500 < radius T := by
  let L := MeanGraph.L U D (adjust 1)
  let C := MeanGraph.C U D (adjust 1)
  let R := MeanGraph.R U D (adjust 1)
  let P : Example 1 →L[ℝ] Y := (ContinuousLinearMap.fst ℝ Y Y).comp L
  let C' := C.comp ((ContinuousLinearMap.id ℝ Y).prod (ContinuousLinearMap.id ℝ Y))
  have hm (x) : ‖L x‖ ≤ ‖R x‖ := MeanGraph.norm_L_le U D (adjust 1) x
  apply collinear_radius (MeanGraph.norming U D (adjust 1)) C' _ _ P
    (fun x => (_root_.norm_fst_le (L x)).trans (hm x)) _ T ht (MeanGraph.base U D _ T) hc
  · intro y
    change ‖R (C (y,y))‖ ≤ _
    unfold R C
    rw [MeanGraph.R_C,Prod.norm_def,max_self]
  · intro y i
    exact adjust_diag i y
  intro x hx i
  exact adjust_error _ ((hm x).trans hx) i

theorem sequence_collinear_radius (T : SeqGraph q →L[ℝ] SeqGraph q) (ht : ‖T‖ = 1)
    (hc : Collinear (SeqGraph.Q q) T) : 239/500 < radius T := by
  exact collinear_radius (SeqGraph.norming q) (SeqGraph.C q) (fun _ => (SeqGraph.R_C q _).le)
    (fun _ _ => rfl) (SeqGraph.L q) (SeqGraph.norm_L_le q)
    (fun x _ i => by rw [SeqGraph.Q_apply,sub_self,abs_zero]; norm_num)
    T ht (five_constraints.2.2.2.1 T) hc

theorem mean_rank_one : 239/500 ≤ rankOneIndex (Example 1) := by
  apply le_csInf MeanGraph.rankOne_nonempty
  rintro _ ⟨T,ht,hr,rfl⟩
  exact (mean_collinear_radius T ht (collinear_of_rank_one _ T hr)).le

theorem sequence_rank_one : 239/500 ≤ rankOneIndex (SeqGraph q) := by
  apply le_csInf MeanGraph.rankOne_nonempty
  rintro _ ⟨T,ht,hr,rfl⟩
  exact (sequence_collinear_radius T ht (collinear_of_rank_one _ T hr)).le

theorem separated : index (Example 1) < rankOneIndex (Example 1) ∧
    index (SeqGraph q) < rankOneIndex (SeqGraph q) := by
  rw [exact_index_one,sequence_exact]
  exact ⟨lt_of_lt_of_le (by norm_num) mean_rank_one,
    lt_of_lt_of_le (by norm_num) sequence_rank_one⟩

#print axioms near_pair
#print axioms ray_obstruction
#print axioms collinear_radius
#print axioms mean_rank_one
#print axioms sequence_rank_one
#print axioms separated
end Winter.Numerical.Five
