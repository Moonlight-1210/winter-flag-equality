import NumericalFamilyRay
import NumericalFamilyIndex

/-! A quantitative rank-one gap at the far end of the constant-index path. -/
noncomputable section
open Set Module WithLp
namespace Winter.Numerical.Five.Family.Gap
set_option backward.isDefEq.respectTransparency false

variable {A : ℝ}

def v (i : Fin 5) : ℝ := if i = 0 then 1 else -1
def rayVector (b : Bool) : Y := pt 0 1 (if b then 0 else (23/200:ℝ) • v)

theorem pattern_bound : ‖v‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  unfold v
  split <;> norm_num

theorem rayVector_bound (b : Bool) : ‖rayVector b‖ ≤ cost b := by
  cases b <;> norm_num [cost,rayVector,norm_pt,norm_smul]
  linarith [pattern_bound]

theorem rayVector_rows (A : ℝ) (b : Bool) (i) :
    line A 1 i (rayVector b,rayVector b) = ray A b i := by
  rw [line_apply]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    cases b <;> norm_num [rayVector,ray,v,weight,pt,a,Family.b,B,C,Fin.ext_iff]
  ring

theorem rayVector_sub :
    rayVector false - rayVector true = (23/200:ℝ) • core v := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · simp [rayVector,core,pt]
  apply WithLp.ofLp_injective
  simp [rayVector,core,pt]

theorem budget (A : ℝ) (y : Y × Y) (hy : ‖y‖ ≤ 4863/10000) (i) :
    -‖y.1.snd.snd‖ - 1/50000 ≤ line A 1 i y - (a 1 i*y.1.fst + b A 1 i*y.1.snd.fst) ∧
    line A 1 i y - (a 1 i*y.1.fst + b A 1 i*y.1.snd.fst) ≤ ‖y.1.snd.snd‖ + 1/50000 := by
  have hm : |weight i y.1| ≤ ‖y.1.snd.snd‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm y.1.snd.snd i
  have hw := abs_le.mp hm
  have hd := abs_le.mp ((weight_le i y.1).trans ((_root_.norm_fst_le y).trans hy))
  have he := abs_le.mp ((weight_le i y.2).trans ((_root_.norm_snd_le y).trans hy))
  rw [line_apply]
  constructor <;> linarith

theorem only_zero (y : Y × Y) (hy : ‖y‖ ≤ 4863/10000) (i : Fin 5) (hi : i ≠ 0) :
    |line A 1 i y| ≤ 9999/10000 := by
  have ha := abs_le.mp (le_refl |y.1.fst|)
  have hb := abs_le.mp (le_refl |y.1.snd.fst|)
  have hsum : |y.1.fst| + |y.1.snd.fst| + ‖y.1.snd.snd‖ ≤ 4863/10000 :=
    (norm_pt _ _ _).symm.le.trans ((_root_.norm_fst_le y).trans hy)
  have hw := budget A y hy i
  rw [abs_le]
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [a,b,C,B,Fin.ext_iff] at hw <;> constructor <;> linarith [norm_nonneg y.1.snd.snd]

theorem near_pair (hA : Range A) (y : Y × Y) (hy : ‖y‖ ≤ 4863/10000) (h : 9999/10000 ≤ |line A 1 0 y|)
    (i) (hi : near i) : 21/25 ≤ |line A 1 i y| := by
  have ha := abs_le.mp (le_refl |y.1.fst|)
  have hb := abs_le.mp (le_refl |y.1.snd.fst|)
  have hsum : |y.1.fst| + |y.1.snd.fst| + ‖y.1.snd.snd‖ ≤ 4863/10000 :=
    (norm_pt _ _ _).symm.le.trans ((_root_.norm_fst_le y).trans hy)
  have hw := budget A y hy i
  have h₀ := budget A y hy 0
  have hlo : A * y.1.snd.fst ≤ 0 ∨ A * y.1.snd.fst ≤ 2057/1000 * y.1.snd.fst := by
    rcases le_total y.1.snd.fst 0 with hz|hz
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos hA.valid.pos.le hz)
    exact Or.inr (mul_le_mul_of_nonneg_right hA.2 hz)
  have hhi : 0 ≤ A * y.1.snd.fst ∨ 2057/1000 * y.1.snd.fst ≤ A * y.1.snd.fst := by
    rcases le_total 0 y.1.snd.fst with hz|hz
    · exact Or.inl (mul_nonneg hA.valid.pos.le hz)
    exact Or.inr (mul_le_mul_of_nonpos_right hA.2 hz)
  have hh := norm_nonneg y.1.snd.snd
  rw [le_abs] at h ⊢
  rcases hi with rfl|rfl <;> norm_num [a,b,C,B,Fin.ext_iff] at hw h₀ <;>
    rcases h with h|h
  · left; rcases hlo with h|h <;> linarith
  · right; rcases hhi with h|h <;> linarith
  · left; rcases hlo with h|h <;> linarith
  right
  rcases hhi with h|h <;> linarith

abbrev X (A : ℝ) := Space (line A 1)
abbrev R (A : ℝ) := MeanGraph.R U D (line A 1)
abbrev L (A : ℝ) := MeanGraph.L U D (line A 1)
abbrev Q (A : ℝ) := MeanGraph.Q U D (line A 1)
def diag (A : ℝ) : Y →L[ℝ] X A :=
  (MeanGraph.C U D (line A 1)).comp ((ContinuousLinearMap.id ℝ Y).prod (ContinuousLinearMap.id ℝ Y))

theorem diag_norm (A : ℝ) (y : Y) : ‖R A (diag A y)‖ = ‖y‖ := by
  change ‖MeanGraph.R U D (line A 1) (MeanGraph.C U D (line A 1) (y,y))‖ = _
  rw [MeanGraph.R_C,Prod.norm_def,max_self]

theorem diag_core (A : ℝ) (i) : Q A i (diag A (core v)) = v i := by
  change line A 1 i (core v,core v) = _
  rw [(line_good A 1).on_core]
  ring

theorem ray_obstruction (hA : Range A) (f : StrongDual ℝ (X A))
    (h0 : ∀ z, ‖z‖ ≤ 1 → |Q A 0 z| = 1 → |f z| ≤ 4863/10000)
    (h1 : ∀ i, near i → ∀ z, ‖z‖ ≤ 1 → |Q A i z| = 1 → |f z| ≤ 29/50)
    (x : X A) (hx : ‖x‖ < 1) (hfx : 9999/10000 < |f x|) : False := by
  have hn : Norming (R A) (Q A) := MeanGraph.norming U D _
  let g (b) := diag A (rayVector b)
  refine ray_conflict hA hn f g (fun b => (diag_norm A _).le.trans (rayVector_bound b))
    (fun b i => rayVector_rows A b i) ?_ h0 h1 x hx hfx
  have hv : |f (diag A (core v))| ≤ 4863/10000 := by
    apply h0
    · apply (hn _ _).mpr
      refine ⟨?_,fun i => ?_⟩
      · rw [diag_norm,core_norm]
        exact pattern_bound
      rw [diag_core,← Real.norm_eq_abs]
      exact (norm_le_pi_norm v i).trans pattern_bound
    rw [diag_core]
    exact abs_one
  unfold g
  rw [← map_sub,← map_sub,rayVector_sub,map_smul,map_smul,smul_eq_mul,abs_le]
  constructor <;> linarith [abs_le.mp hv]

theorem collinear_radius (hA : Range A) (T : X A →L[ℝ] X A) (ht : ‖T‖ = 1)
    (hc : Collinear (Q A) T) : 4863/10000 < radius T := by
  by_contra! hr
  have hn : Norming (R A) (Q A) := MeanGraph.norming U D _
  have hb : ‖(R A).comp T‖ ≤ radius T := MeanGraph.base U D _ T
  obtain ⟨x,hx,hx'⟩ := T.exists_lt_apply_of_lt_opNorm
    (r := 9999/10000) (by rw [ht]; norm_num)
  have hv : ‖R A (T x)‖ ≤ 4863/10000 := (((R A).comp T).le_opNorm x).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hx.le).trans (hb.trans hr))
  have hy : ‖L A (T x)‖ ≤ 4863/10000 := (MeanGraph.norm_L_le U D _ _).trans hv
  have hx₀ : 9999/10000 < |Q A 0 (T x)| := by
    by_contra! h
    apply hx'.not_ge
    apply (hn _ _).mpr
    refine ⟨hv.trans (by norm_num),fun i => ?_⟩
    by_cases hi : i = 0
    · exact hi ▸ h
    exact only_zero _ hy i hi
  have hqi (i) (hi : near i) : 21/25 ≤ |Q A i (T x)| := near_pair hA _ hy hx₀.le i hi
  have hQ (i) : ‖Q A i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro y hy
    rw [Real.norm_eq_abs]
    exact ((hn _ _).mp hy.le).2 i
  have hh (i) (z : X A) (hz : ‖z‖ ≤ 1) (hh : |Q A i z| = 1) :
      |Q A i (T z)| ≤ 4863/10000 := (saturated_bound T (hQ i) ⟨hz,hh⟩).trans hr
  refine ray_obstruction hA ((Q A 0).comp T) (hh 0) ?_ x hx hx₀
  intro i hi z hz he'
  have hk : |Q A 0 (T x)| ≤ 1 := ((hn _ _).mp
    ((T.le_opNorm x).trans (by rw [ht,one_mul]; exact hx.le : ‖T‖*‖x‖ ≤ 1))).2 0
  have hmul : |Q A 0 (T z)| * (21/25) ≤ 4863/10000 := by
    apply (mul_le_mul_of_nonneg_left (hqi i hi) (abs_nonneg _)).trans
    rw [← abs_mul,hc i hi z x,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hk).trans (hh i z hz he')
  change |Q A 0 (T z)| ≤ _
  linarith

theorem rankOne_last (hA : Range A) : 4863/10000 ≤ rankOneIndex (Space (line A 1)) := by
  apply le_csInf MeanGraph.rankOne_nonempty
  rintro _ ⟨T,ht,hr,rfl⟩
  exact (collinear_radius hA T ht (collinear_of_rank_one _ T hr)).le

#print axioms rankOne_last
end Winter.Numerical.Five.Family.Gap
