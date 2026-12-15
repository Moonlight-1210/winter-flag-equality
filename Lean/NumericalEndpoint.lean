import NumericalThresholdFive
import NumericalMeanPath
import NumericalGraph

/-!
Exact numerical index at the initial point of the fixed-perturbation
family. A rank-one operator attains the index. Throughout the path
the extension cost is unchanged, including its strict endpoints.
-/
noncomputable section
open Set MeasureTheory Module
namespace Winter.Numerical
set_option backward.isDefEq.respectTransparency false

namespace MeanGraph
variable {M I J Y : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    [μ.WeaklyRegular] [NullSingletonClass μ] [Fintype J] [Fintype I]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Y →ₗᵢ[ℝ] (J → ℝ)) (q : I → StrongDual ℝ Y)

/-- A norm-one functional on one copy, with a gap controlled by its mean. -/
theorem centered_observation (j : J) :
    ∃ f : StrongDual ℝ (MeanGraph μ D q), ‖f‖ = 1 ∧
      ∀ x, ‖x‖ ≤ 1 → |f x| + |D (L μ D q x) j| ≤ 1 := by
  obtain ⟨σ,hσ⟩ := DensitySign.balanced μ
  let F := (σ * positiveSign).obs μ
  have hF : ‖F‖ = 1 := (DensitySign.obs_norm μ _).trans probReal_univ
  have hgap (b : C(M,ℝ)) (hb : ‖b‖ ≤ 1) : |F b| + |mean μ b| ≤ 1 :=
    (DensitySign.obs_gap μ positiveSign σ hσ hb).trans_eq probReal_univ
  let f : StrongDual ℝ (MeanGraph μ D q) :=
    F.comp ((ContinuousLinearMap.proj j).comp (R μ D q))
  have hg (x) (hx : ‖x‖ ≤ 1) : |f x| + |D (L μ D q x) j| ≤ 1 := by
    rw [(coordinates μ D q x).1]
    exact hgap (R μ D q x j) ((norm_le_pi_norm (R μ D q x) j).trans (((norming μ D q _ _).mp hx).1))
  refine ⟨f,le_antisymm ?_ ?_,hg⟩
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro x hx
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hg x hx.le)
  by_contra! hl
  have h1 : ‖(1:C(M,ℝ))‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr
    (fun _ => by simp)
  have hzero : F 1 = 0 := by
    have h := hgap _ h1
    rw [mean_one,abs_one] at h
    exact abs_nonpos_iff.mp (by linarith)
  obtain ⟨b,hb,hb'⟩ := F.exists_lt_apply_of_lt_opNorm
    (r := (1 + ‖f‖)/2) (by linarith)
  rw [Real.norm_eq_abs] at hb'
  let c := b - mean μ b • (1:C(M,ℝ))
  have hc : mean μ c = 0 := by simp [c,mean_one]
  have hc' : ‖c‖ ≤ 1 + |mean μ b| := by
    apply (norm_sub_le _ _).trans
    apply add_le_add hb.le
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  obtain ⟨x,hx,hx',hq⟩ := mean_closed μ D q j c hc
  have hxn : ‖x‖ ≤ ‖c‖ := by
    apply (norming μ D q _ _).mpr
    constructor
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro k
      by_cases hk : k = j
      · rw [hk,hx]
      rw [hx' k hk,norm_zero]
      exact norm_nonneg _
    intro i
    rw [hq,abs_zero]
    exact norm_nonneg _
  have hfx : f x = F b := by
    change F (R μ D q x j) = _
    rw [hx]
    simp [c,hzero]
  have hfb : ‖f x‖ ≤ ‖f‖ + |mean μ b| := by
    calc
      _ ≤ ‖f‖ * (1 + |mean μ b|) :=
        (f.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hxn.trans hc') (norm_nonneg _))
      _ ≤ _ := by
        rw [mul_add,mul_one]
        exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hl.le)
  rw [hfx,Real.norm_eq_abs] at hfb
  linarith [hgap b hb.le]

end MeanGraph

namespace Five
open MeanGraph

/-- At the unperturbed main coefficients, saturation at observation 0
forces both opposite sign copies to have large absolute mean. -/
theorem endpoint_active (y : Y × Y) (hy : ‖y‖ ≤ 1) (he : |adjust 0 0 y| = 1) :
    99997/100001 ≤ |D y (true,true,true,0)| := by
  have hd : |D y (true,false,false,0)| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (D y) _).trans ((D.norm_map y).le.trans hy)
  have hw := abs_le.mp ((weight_le 0 y.2).trans ((_root_.norm_snd_le y).trans hy))
  rw [adjust_apply,abs_eq zero_le_one] at he
  rw [abs_le,D_apply] at hd
  rw [D_apply,le_abs]
  simp only [if_true,Bool.false_eq_true,if_false] at hd ⊢
  rcases he with he|he
  · left
    linarith
  right
  linarith

theorem rank_one_endpoint : 50000/50001 ∈ rankOneTests (Example 0) := by
  obtain ⟨f,hf,hgap⟩ := centered_observation U D (adjust 0) (true,true,true,0)
  let v (i : Fin 5) : ℝ := if i = 0 then 1 else 0
  have hv : ‖v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    unfold v
    split <;> norm_num
  let g := C U D (adjust 0) (amplify v)
  have hq (i) : Q U D (adjust 0) i g = v i := amplify_section 0 v i
  have hg : ‖R U D (adjust 0) g‖ ≤ 50000/50001 := by
    unfold g
    rw [R_C]
    exact (amplify.le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans amplify_bound)
  have hn := norming U D (adjust 0)
  have hg' : ‖g‖ = 1 := by
    apply le_antisymm
    · refine (hn _ _).mpr ⟨hg.trans (by norm_num),fun i => ?_⟩
      rw [hq,← Real.norm_eq_abs]
      exact (norm_le_pi_norm v i).trans hv
    have hh := ((hn g ‖g‖).mp le_rfl).2 0
    rw [hq,show v 0 = 1 from rfl,abs_one] at hh
    exact hh
  let T := f.smulRight g
  have hT : ‖T‖ = 1 := by
    unfold T
    rw [ContinuousLinearMap.norm_smulRight_apply,hf,hg',one_mul]
  refine ⟨T,hT,?_,le_antisymm (index_zero.trans (index_le _ hT)) ?_⟩
  · have hfn : f ≠ 0 := by
      intro he
      have hu : ‖f‖ ≤ 0 := by
        apply f.opNorm_le_bound le_rfl
        intro x
        rw [he]
        change ‖(0:ℝ)‖ ≤ 0 * ‖x‖
        simp
      linarith
    have hgn : g ≠ 0 := norm_ne_zero_iff.mp (hg'.trans_ne one_ne_zero)
    unfold T
    rw [ContinuousLinearMap.range_smulRight_apply hfn,finrank_span_singleton hgn]
  apply radius_le_active hn (by norm_num)
  · intro x hx
    unfold T
    rw [ContinuousLinearMap.smulRight_apply,map_smul,norm_smul]
    have hfx : ‖f x‖ ≤ 1 := (f.le_opNorm x).trans (by rw [hf,one_mul]; exact hx)
    exact (mul_le_of_le_one_left (norm_nonneg _) hfx).trans hg
  intro i x hx hi
  unfold T
  rw [ContinuousLinearMap.smulRight_apply,map_smul,hq,smul_eq_mul]
  by_cases he : i = 0
  · subst i
    rw [show v 0 = 1 from rfl,mul_one]
    have h := endpoint_active (L U D (adjust 0) x)
      ((norm_L_le U D (adjust 0) x).trans ((hn _ _).mp hx).1) hi
    linarith [hgap x hx]
  simp [v,he]
  norm_num

theorem index_exact :
    index (Example 0) = 50000/50001 ∧ rankOneIndex (Example 0) = 50000/50001 := by
  have hm : index (Example 0) ≤ rankOneIndex (Example 0) := by
    refine le_csInf ⟨_,rank_one_endpoint⟩ ?_
    rintro _ ⟨T,hT,_,rfl⟩
    exact index_le T hT
  have hu : rankOneIndex (Example 0) ≤ 50000/50001 := by
    refine csInf_le ⟨0,?_⟩ rank_one_endpoint
    rintro _ ⟨T,_,_,rfl⟩
    exact radius_nonneg T
  exact ⟨le_antisymm (hm.trans hu) index_zero,le_antisymm hu (index_zero.trans hm)⟩

theorem fixed_profile_continuous : Continuous (fun s : ℝ => index (Example s)) := by
  have hh : adjust = fun s i => adjust 0 i + s • (adjust 1 i - adjust 0 i) := by
    funext s i
    apply ContinuousLinearMap.ext
    intro y
    change adjust s i y = adjust 0 i y + s * (adjust 1 i y - adjust 0 i y)
    simp only [adjust_apply]
    ring
  unfold Example
  rw [hh]
  exact affine_path U D (adjust 0) (fun i => adjust 1 i - adjust 0 i)

/-- The entire profile of admissible extension costs on all initial
intervals can be held fixed while the numerical index varies. -/
theorem fixed_profile_continuum {r : ℝ} (hl : 28/59 ≤ r) (hr : r ≤ 50000/50001) :
    ∃ s ∈ Icc (0:ℝ) 1, index (Example s) = r ∧
      ∀ p : unitInterval, p < 1 → ∀ K : ℝ, 1 ≤ K →
        (Interpolates s p K ↔ 50000/50001 + (p:ℝ) < (1-p)*K) := by
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' zero_le_one fixed_profile_continuous.continuousOn
    (show r ∈ Icc _ _ from ⟨index_upper.trans hl,hr.trans_eq index_exact.1.symm⟩)
  exact ⟨s,hs,he,interpolates_iff s⟩

#print axioms MeanGraph.centered_observation
#print axioms rank_one_endpoint
#print axioms index_exact
#print axioms fixed_profile_continuum
end Five
end Winter.Numerical
