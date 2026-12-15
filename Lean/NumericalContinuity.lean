import NumericalBall
import Mathlib.Tactic.Positivity
/-!
Continuity of the real numerical index in multiplicative distance.
A norming functional at x+cTx gives a quadratic bound directly,
without differentiability or a power series expansion.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace Winter.Numerical
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem norming_pair_bound (T : X →L[ℝ] X) {φ : StrongDual ℝ X} {y : X}
    (hφ : ‖φ‖ = 1) (hy : φ y = ‖y‖) : |φ (T y)| ≤ radius T * ‖y‖ := by
  by_cases h : y = 0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  have h₁ : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  have h₂ : φ (‖y‖⁻¹ • y) = 1 := by
    rw [map_smul,smul_eq_mul,hy,inv_mul_cancel₀ hp.ne']
  have hv := value_le T h₁ hφ h₂
  rwa [map_smul,map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp,mul_comm ‖y‖] at hv

theorem index_mul_norm (T : X →L[ℝ] X) : index X * ‖T‖ ≤ radius T := by
  by_cases h : T = 0
  · rw [h,norm_zero,mul_zero]
    exact radius_nonneg _
  have hp := norm_pos_iff.mpr h
  let S := ‖T‖⁻¹ • T
  have hs : ‖S‖ = 1 := by
    unfold S
    exact (norm_smul_of_nonneg (inv_pos.mpr hp).le T).trans (inv_mul_cancel₀ hp.ne')
  rw [← le_div_iff₀ hp]
  apply (index_le S hs).trans
  apply Real.sSup_le _ (div_nonneg (radius_nonneg _) hp.le)
  rintro _ ⟨x,φ,hx,hφ,he,rfl⟩
  change |φ (‖T‖⁻¹ • T x)| ≤ _
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (value_le T hx hφ he) hp.le

theorem radius_quadratic [Nontrivial X] {T : X →L[ℝ] X} (hT : ‖T‖ = 1) (x : X) (c : ℝ) :
    ‖x + c • T x‖ ≤ (1+|c| * radius T+2*|c|^2)*‖x‖ := by
  let y := x + c • T x
  have ht : ‖T x‖ ≤ ‖x‖ := by simpa [hT] using T.le_opNorm x
  have ht' : ‖T (T x)‖ ≤ ‖x‖ := by
    simpa [hT] using (T.le_opNorm (T x)).trans
      (mul_le_mul_of_nonneg_left ht (norm_nonneg T))
  have hy : ‖y‖ ≤ (1+|c|)*‖x‖ := by
    unfold y
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,add_mul,one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  obtain ⟨φ,hφ,hφ'⟩ := exists_dual_vector' ℝ y
  have hy' : φ y = ‖y‖ := hφ'
  have hb (z : X) : |φ z| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact (φ.le_opNorm _).trans_eq (by rw [hφ,one_mul])
  have hn := (norming_pair_bound T hφ hy').trans
    (mul_le_mul_of_nonneg_left hy (radius_nonneg T))
  have h₀ : |φ (T x)| ≤ radius T * ((1+|c|)*‖x‖) + |c| * ‖x‖ := by
    rw [show φ (T x) = φ (T y) - c * φ (T (T x)) by
      unfold y; rw [map_add,map_smul,map_add,map_smul,smul_eq_mul,add_sub_cancel_right]]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add hn (mul_le_mul_of_nonneg_left ((hb _).trans ht') (abs_nonneg _))
  have h₁ : radius T ≤ 1 := (radius_le T).trans_eq hT
  change ‖y‖ ≤ _
  rw [← hy']
  unfold y
  rw [map_add,map_smul,smul_eq_mul]
  have he := (le_abs_self (c * φ (T x))).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left h₀ (abs_nonneg c)))
  linarith only [he,(le_abs_self (φ x)).trans (hb x),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ |c|^2 * ‖x‖ by positivity)]


/-- A conjugate of a norm-one operator has its numerical radius
controlled with an explicit error. The two comparison constants need
not coincide. -/
theorem conjugate_radius [Nontrivial X]
    (F : X →L[ℝ] Y) (G : Y →L[ℝ] X) (hFG : ∀ y, F (G y) = y)
    {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (hA : 1 ≤ a*b)
    (hf : ∀ x, ‖F x‖ ≤ a*‖x‖) (hg : ∀ y, ‖G y‖ ≤ b*‖y‖)
    {T : X →L[ℝ] X} (hT : ‖T‖ = 1) {h : ℝ} (hh : 0 < h) :
    h * radius (F.comp (T.comp G)) ≤ a*b*(1+h*radius T+2*h^2)-1 := by
  let S := F.comp (T.comp G)
  let k := 1+h*radius T+2*h^2
  have hk : 1 ≤ k := by unfold k; nlinarith [radius_nonneg T]
  have hk' : 0 ≤ k := zero_le_one.trans hk
  have hstep (y : Y) (hy : ‖y‖ = 1) (c : ℝ) (hc : |c| = h) :
      ‖y + c • S y‖ ≤ a*b*k := by
    have hm := radius_quadratic hT (G y) c
    rw [hc] at hm
    have he : y + c • S y = F (G y + c • T (G y)) := by
      rw [map_add,map_smul,hFG]; rfl
    have hg' := hg y
    rw [hy,mul_one] at hg'
    rw [he]
    apply (hf _).trans
    exact (mul_le_mul_of_nonneg_left
      (hm.trans (mul_le_mul_of_nonneg_left hg' hk')) ha).trans_eq (by ring)
  change h * radius S ≤ a*b*k - 1
  rw [mul_comm,← le_div_iff₀ hh]
  apply Real.sSup_le _ (div_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hA hk)) hh.le)
  rintro _ ⟨y,φ,hy,hφ,he,rfl⟩
  rw [le_div_iff₀ hh,mul_comm]
  have aux (c : ℝ) (hc : |c| = h) : 1 + c*φ (S y) ≤ a*b*k := by
    have hm := φ.le_opNorm (y+c • S y)
    rw [hφ,one_mul,Real.norm_eq_abs,map_add,map_smul,smul_eq_mul,he] at hm
    exact (le_abs_self _).trans (hm.trans (hstep _ hy c hc))
  rcases le_total 0 (φ (S y)) with hu|hu
  · rw [abs_of_nonneg hu]
    linarith [aux h (abs_of_pos hh)]
  rw [abs_of_nonpos hu]
  linarith [aux (-h) (by rw [abs_neg,abs_of_pos hh])]

def distortion (A h : ℝ) : ℝ := A*(A-1)/h + (A^2-1) + 2*A^2*h

theorem index_compare [Nontrivial X]
    (F : X →L[ℝ] Y) (G : Y →L[ℝ] X) (hGF : ∀ x, G (F x) = x) (hFG : ∀ y, F (G y) = y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 1 ≤ a*b)
    (hf : ∀ x, ‖F x‖ ≤ a*‖x‖) (hg : ∀ y, ‖G y‖ ≤ b*‖y‖) {h : ℝ} (hh : 0 < h) :
    index Y - index X ≤ distortion (a*b) h := by
  rw [sub_le_comm]
  apply lower_index
  intro T hT
  let S := F.comp (T.comp G)
  have hn : 1 ≤ a*b*‖S‖ := by
    rw [← hT]
    apply T.opNorm_le_bound (by positivity)
    intro x
    have he : T x = G (S (F x)) := by
      simp only [S,ContinuousLinearMap.comp_apply,hGF]
    rw [he]
    apply (hg _).trans
    exact (mul_le_mul_of_nonneg_left
      ((S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf x) (norm_nonneg S))) hb).trans_eq
      (by ring)
  have hY : index Y ≤ a*b*radius S := by
    have h₁ := mul_le_mul_of_nonneg_left hn (index_nonneg Y)
    have h₂ := mul_le_mul_of_nonneg_left (index_mul_norm S) (mul_nonneg ha hb)
    linarith
  have hs : h*radius S ≤ a*b*(1+h*radius T+2*h^2)-1 :=
    conjugate_radius F G hFG ha hb hA hf hg hT hh
  have h₁ := mul_le_mul_of_nonneg_left hY hh.le
  have h₂ := mul_le_mul_of_nonneg_left hs (mul_nonneg ha hb)
  have h₃ := mul_le_mul_of_nonneg_left ((radius_le T).trans_eq hT)
    (mul_nonneg hh.le (sub_nonneg.mpr (one_le_pow₀ hA (n := 2))))
  apply (mul_le_mul_iff_right₀ hh).mp
  have h₄ : h * distortion (a*b) h =
      a*b*(a*b-1) + h*((a*b)^2-1) + 2*(a*b)^2*h^2 := by
    unfold distortion
    field_simp
  rw [mul_sub,h₄]
  linarith only [h₁,h₂,h₃]

theorem index_distortion [Nontrivial X] [Nontrivial Y]
    (F : X →L[ℝ] Y) (G : Y →L[ℝ] X) (hGF : ∀ x, G (F x) = x) (hFG : ∀ y, F (G y) = y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 1 ≤ a*b)
    (hf : ∀ x, ‖F x‖ ≤ a*‖x‖) (hg : ∀ y, ‖G y‖ ≤ b*‖y‖) {h : ℝ} (hh : 0 < h) :
    |index Y - index X| ≤ distortion (a*b) h := by
  have h₁ := index_compare F G hGF hFG ha hb hA hf hg hh
  have h₂ := index_compare G F hFG hGF hb ha (by rwa [mul_comm]) hg hf hh
  rw [mul_comm b a] at h₂
  exact abs_le.mpr ⟨by linarith,h₁⟩

theorem continuous_index {P : Type*} [TopologicalSpace P] (E : P → Type*)
    [∀ t, NormedAddCommGroup (E t)] [∀ t, NormedSpace ℝ (E t)] [∀ t, Nontrivial (E t)]
    (F : ∀ s t, E s →L[ℝ] E t) (hF : ∀ s t x, F t s (F s t x) = x)
    (a : P → P → ℝ) (ha : ∀ s t, 1 ≤ a s t) (he : ∀ s, a s s = 1)
    (hc : Continuous (fun p : P × P => a p.1 p.2))
    (hb : ∀ s t x, ‖F s t x‖ ≤ a s t * ‖x‖) :
    Continuous (fun s => index (E s)) := by
  rw [continuous_iff_continuousAt]
  intro s
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let h := ε/3
  have hh : 0 < h := by unfold h; positivity
  have h₁ : Continuous (fun t => a s t) := hc.comp (continuous_const.prodMk continuous_id)
  have h₂ : Continuous (fun t => a t s) := hc.comp (continuous_id.prodMk continuous_const)
  have h₃ : Continuous (fun t => distortion (a s t * a t s) h) := by
    unfold distortion
    fun_prop
  have h₄ : distortion (a s s * a s s) h < ε := by
    rw [he]
    unfold distortion h
    norm_num
    linarith
  have hv := (h₃.continuousAt (x := s)).eventually_lt
    (show ContinuousAt (fun _ : P => ε) s from continuousAt_const) h₄
  filter_upwards [hv] with t ht
  rw [Real.dist_eq]
  exact (index_distortion (F s t) (F t s) (hF s t) (hF t s)
    (zero_le_one.trans (ha _ _)) (zero_le_one.trans (ha _ _))
    (one_le_mul_of_one_le_of_one_le (ha s t) (ha t s)) (hb s t) (hb t s) hh).trans_lt ht

#print axioms radius_quadratic
#print axioms index_distortion
#print axioms continuous_index
end Winter.Numerical
