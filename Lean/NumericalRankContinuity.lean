import NumericalCompression
import NumericalMeanPath

/-! The rank-one numerical index varies continuously along an affine
path of observations. The comparison uses conjugation of operators. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Winter.Numerical
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem rankOne_compare [Nontrivial X] [Nontrivial Y]
    (F : X →L[ℝ] Y) (G : Y →L[ℝ] X) (hGF : ∀ x, G (F x) = x) (hFG : ∀ y, F (G y) = y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 1 ≤ a*b)
    (hf : ∀ x, ‖F x‖ ≤ a*‖x‖) (hg : ∀ y, ‖G y‖ ≤ b*‖y‖) {h : ℝ} (hh : 0 < h) :
    rankOneIndex Y - rankOneIndex X ≤ distortion (a*b) h := by
  rw [sub_le_comm]
  apply le_csInf MeanGraph.rankOne_nonempty
  rintro _ ⟨T,hT,hr,rfl⟩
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
  have hY : rankOneIndex Y ≤ a*b*radius S := by
    have h₁ := mul_le_mul_of_nonneg_left hn (MeanGraph.rankOne_limits Y).1
    have h₂ := mul_le_mul_of_nonneg_left (MeanGraph.rankOne_mul_norm (le_refl (rankOneIndex Y)) S
      ((MeanGraph.rankTest_of_one hr).comp F G)) (mul_nonneg ha hb)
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

theorem rankOne_distortion [Nontrivial X] [Nontrivial Y]
    (F : X →L[ℝ] Y) (G : Y →L[ℝ] X) (hGF : ∀ x, G (F x) = x) (hFG : ∀ y, F (G y) = y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 1 ≤ a*b)
    (hf : ∀ x, ‖F x‖ ≤ a*‖x‖) (hg : ∀ y, ‖G y‖ ≤ b*‖y‖) {h : ℝ} (hh : 0 < h) :
    |rankOneIndex Y - rankOneIndex X| ≤ distortion (a*b) h := by
  have h₁ := rankOne_compare F G hGF hFG ha hb hA hf hg hh
  have h₂ := rankOne_compare G F hFG hGF hb ha (by rwa [mul_comm]) hg hf hh
  rw [mul_comm b a] at h₂
  exact abs_le.mpr ⟨by linarith,h₁⟩

theorem continuous_rankOne {P : Type*} [TopologicalSpace P] (E : P → Type*)
    [∀ t, NormedAddCommGroup (E t)] [∀ t, NormedSpace ℝ (E t)] [∀ t, Nontrivial (E t)]
    (F : ∀ s t, E s →L[ℝ] E t) (hF : ∀ s t x, F t s (F s t x) = x)
    (a : P → P → ℝ) (ha : ∀ s t, 1 ≤ a s t) (he : ∀ s, a s s = 1)
    (hc : Continuous (fun p : P × P => a p.1 p.2))
    (hb : ∀ s t x, ‖F s t x‖ ≤ a s t * ‖x‖) :
    Continuous (fun s => rankOneIndex (E s)) := by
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
  exact (rankOne_distortion (F s t) (F t s) (hF s t) (hF t s)
    (zero_le_one.trans (ha _ _)) (zero_le_one.trans (ha _ _))
    (one_le_mul_of_one_le_of_one_le (ha s t) (ha t s)) (hb s t) (hb t s) hh).trans_lt ht


namespace MeanGraph
variable {M I J Y : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    [Fintype J] [Fintype I] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Y →ₗᵢ[ℝ] (J → ℝ)) (q p : I → StrongDual ℝ Y)

variable [Nontrivial Y]
theorem affine_rank_path (f g : I → StrongDual ℝ Y) :
    Continuous (fun t : ℝ => rankOneIndex (MeanGraph μ D (fun i => f i + t • g i))) := by
  let r (t : ℝ) (i : I) := f i + t • g i
  let G := ContinuousLinearMap.pi g
  let a (s t : ℝ) := 1 + |t-s| * ‖G‖
  refine continuous_rankOne (fun t => MeanGraph μ D (r t))
    (fun s t => changeObs μ D (r s) (r t))
    (fun s t => change_inverse μ D (r s) (r t)) a
    (fun _ _ => le_add_of_nonneg_right (by positivity)) (by simp [a]) ?_ ?_
  · unfold a
    fun_prop
  intro s t x
  apply change_bound μ D (r s) (r t) (by positivity) _ x
  intro i y
  have h : |g i y| ≤ ‖G‖*‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (G y) i).trans (G.le_opNorm y)
  have he : r t i y - r s i y = (t-s)*g i y := by
    change f i y + t*g i y - (f i y + s*g i y) = _
    ring
  rw [he,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

end MeanGraph

#print axioms rankOne_distortion
#print axioms continuous_rankOne
#print axioms MeanGraph.affine_rank_path
end Winter.Numerical
