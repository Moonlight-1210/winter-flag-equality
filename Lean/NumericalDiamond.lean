import NumericalBall
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-! Norming functionals whose two saturating faces generate the ball.
The property is inherited when adjoining a real summand in the one-norm. -/
noncomputable section
open Set WithLp
namespace Winter.Numerical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def BallFaces (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∃ (J : Type) (f : J → StrongDual ℝ Y), Nonempty J ∧ (∀ j, ‖f j‖ ≤ 1) ∧
    (∀ y : Y, ∀ b : ℝ, 0 ≤ b → (∀ j, |f j y| ≤ b) → ‖y‖ ≤ b) ∧
    ∀ j, Metric.closedBall (0 : Y) 1 ⊆ convexHull ℝ (saturated (f j))

theorem cube_faces : BallFaces (Fin 3 → ℝ) := by
  let f : Fin 3 → StrongDual ℝ (Fin 3 → ℝ) := fun i => ContinuousLinearMap.proj i
  refine ⟨_,f,inferInstance,?_,?_,?_⟩
  · intro i
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro x hx
    exact (norm_le_pi_norm x i).trans_eq hx
  · intro y b hb h
    exact (pi_norm_le_iff_of_nonneg hb).mpr (fun i => by rw [Real.norm_eq_abs]; exact h i)
  intro i x hx
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  have h := (pi_norm_le_iff_of_nonneg zero_le_one).mp hx
  let p (r : ℝ) (j : Fin 3) := if j = i then r else x j
  have hp (r) (hr : |r| = 1) : p r ∈ convexHull ℝ (saturated (f i)) := by
    apply subset_convexHull
    refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_,?_⟩
    · intro j
      by_cases hj : j = i
      · simp [p,hj,Real.norm_eq_abs,hr]
      simpa [p,hj] using h j
    change |p r i| = 1
    simp [p,hr]
  have hi := h i
  rw [Real.norm_eq_abs,abs_le] at hi
  have he : ((1+x i)/2) • p 1 + ((1-x i)/2) • p (-1) = x := by
    ext j
    by_cases hj : j = i <;> simp [p,hj] <;> ring
  rw [← he]
  exact convex_convexHull ℝ _ (hp 1 (by norm_num)) (hp (-1) (by norm_num))
    (by linarith) (by linarith) (by ring)

abbrev Diamond (Y : Type) := WithLp 1 (ℝ × Y)

def diamondTest (f : StrongDual ℝ Y) (s : ℝ) : StrongDual ℝ (Diamond Y) :=
  { toFun := fun x => s * x.fst + f x.snd
    map_add' := by intro x y; simp; ring
    map_smul' := by intro x y; simp; ring
    cont := by fun_prop }

theorem diamond_hull (g : StrongDual ℝ (Diamond Y))
    (ha : |g (toLp 1 (1,0))| = 1)
    (hb : ∀ y : Y, ‖y‖ ≤ 1 → toLp 1 ((0:ℝ),y) ∈ convexHull ℝ (saturated g)) :
    Metric.closedBall (0 : Diamond Y) 1 ⊆ convexHull ℝ (saturated g) := by
  let e : Diamond Y := toLp 1 (1,0)
  have he : ‖e‖ = 1 := by simp [e]
  have hp : e ∈ convexHull ℝ (saturated g) := subset_convexHull ℝ _ ⟨he.le,ha⟩
  have hm : -e ∈ convexHull ℝ (saturated g) :=
    subset_convexHull ℝ _ ⟨by rw [norm_neg,he],by rw [map_neg,abs_neg]; exact ha⟩
  rintro x hx
  rw [Metric.mem_closedBall,dist_zero_right,prod_norm_eq_of_L1,Real.norm_eq_abs] at hx
  let a := |x.fst|
  have ha' : 0 ≤ a := abs_nonneg _
  have hl : ‖x.snd‖ ≤ 1-a := by unfold a; linarith
  have he' : 0 ≤ 1-a := (norm_nonneg _).trans hl
  obtain ⟨y,hy,hy'⟩ : ∃ y : Y, ‖y‖ ≤ 1 ∧ (1-a) • y = x.snd := by
    rcases he'.eq_or_lt with h|h
    · exact ⟨0,by simp,by rw [← h,zero_smul]; exact (norm_le_zero_iff.mp (hl.trans h.ge)).symm⟩
    refine ⟨(1-a)⁻¹ • x.snd,?_,smul_inv_smul₀ h.ne' _⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h,mul_one]
    exact hl
  let v := if 0 ≤ x.fst then e else -e
  have hv : v ∈ convexHull ℝ (saturated g) := by unfold v; split <;> assumption
  have hsum : a • v + (1-a) • toLp 1 ((0:ℝ),y) = x := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · by_cases h : 0 ≤ x.fst
      · simp [v,h,e,a,abs_of_nonneg h]
      simp [v,h,e,a,abs_of_neg (lt_of_not_ge h)]
    by_cases h : 0 ≤ x.fst <;> simp [v,h,e,hy']
  exact hsum ▸ convex_convexHull ℝ _ hv (hb y hy) ha' he' (by ring)

#print axioms cube_faces
#print axioms diamond_hull
end Winter.Numerical

namespace Winter.Numerical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem BallFaces.diamond (h : BallFaces Y) : BallFaces (Diamond Y) := by
  obtain ⟨J,f,hn,hf,hb,hh⟩ := h
  let g (j : J × Bool) := diamondTest (f j.1) (if j.2 then 1 else -1)
  refine ⟨_,g,inferInstance,?_,?_,?_⟩
  · rintro ⟨j,s⟩
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro x hx
    rw [Real.norm_eq_abs]
    change |(if s then (1:ℝ) else -1) * x.fst + f j x.snd| ≤ 1
    apply (abs_add_le _ _).trans
    have hj : |f j x.snd| ≤ ‖x.snd‖ := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hf j))
    rw [prod_norm_eq_of_L1,Real.norm_eq_abs] at hx
    cases s <;> simp <;> linarith
  · intro x b hb' hx
    have hv (j) : |x.fst| + |f j x.snd| ≤ b := by
      have hp : |(1:ℝ) * x.fst + f j x.snd| ≤ b := hx (j,true)
      have hm : |(-1:ℝ) * x.fst + f j x.snd| ≤ b := hx (j,false)
      obtain ⟨p₁,p₂⟩ := abs_le.mp hp
      obtain ⟨m₁,m₂⟩ := abs_le.mp hm
      rw [abs_eq_max_neg,abs_eq_max_neg]
      rcases le_total x.fst (-x.fst) with hx'|hx' <;>
        rcases le_total (f j x.snd) (-(f j x.snd)) with hy'|hy' <;>
        simp only [max_eq_left hx',max_eq_right hx',max_eq_left hy',max_eq_right hy'] <;> linarith
    obtain ⟨j⟩ := hn
    rw [prod_norm_eq_of_L1,Real.norm_eq_abs]
    rw [add_comm,← le_sub_iff_add_le]
    exact hb _ _ (by linarith [hv j,abs_nonneg (f j x.snd)])
      (fun k => by linarith [hv k])
  rintro ⟨j,s⟩
  apply diamond_hull
  · change |(if s then (1:ℝ) else -1) * 1 + f j 0| = 1
    cases s <;> simp
  intro y hy
  let l : Y →ₗ[ℝ] Diamond Y :=
    { toFun := fun z => toLp 1 ((0:ℝ),z)
      map_add' := by intro a b; apply WithLp.ofLp_injective; simp
      map_smul' := by intro a b; apply WithLp.ofLp_injective; simp }
  have he : l '' saturated (f j) ⊆ saturated (g (j,s)) := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨?_,?_⟩
    · rw [prod_norm_eq_of_L1]
      simpa [l] using hz.1
    change |(if s then (1:ℝ) else -1) * 0 + f j z| = 1
    simpa using hz.2
  have hy' : l y ∈ l '' convexHull ℝ (saturated (f j)) :=
    mem_image_of_mem _ (hh j (by simpa using hy))
  rw [l.image_convexHull] at hy'
  exact convexHull_mono he hy'

#print axioms BallFaces.diamond
end Winter.Numerical
