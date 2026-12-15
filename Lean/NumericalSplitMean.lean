import NumericalMean
/-!
A two-point compression preserving the mean. A continuous cutoff
inside an open set is corrected toward the constant 1 to preserve
the mean exactly, with a uniform estimate on each coordinate.
-/
noncomputable section
open Set MeasureTheory
namespace Winter.Numerical
variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]

omit [T2Space M] in
private theorem part_average {s : Set M} {p : ℝ} (hs : μ.real s = p) (hp : 0 < p) :
    ∃ L : StrongDual ℝ C(M,ℝ), (∀ b, ‖L b‖ ≤ ‖b‖) ∧ ∀ b, p * L b = ∫ x in s, b x ∂μ := by
  let V := positiveSign.obs (μ.restrict s)
  have hv (b) : V b = ∫ x in s, b x ∂μ := by
    change (∫ x in s, 1 * b x ∂μ) = _
    simp
  refine ⟨p⁻¹ • V,?_,?_⟩
  · intro b
    change ‖p⁻¹ • V b‖ ≤ ‖b‖
    rw [norm_smul_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp]
    have h := positiveSign.bounded (μ.restrict s) b
    rw [measureReal_restrict_apply_univ,hs] at h
    exact h
  intro b
  change p * (p⁻¹ * V b) = _
  rw [mul_inv_cancel_left₀ hp.ne',hv]

private theorem inner_bump [μ.OuterRegular] {s : Set M} (hs : IsOpen s)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ f : C(M,ℝ), (∀ x, f x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∉ s, f x = 0) ∧
      μ.real s - δ ≤ mean μ f ∧ mean μ f ≤ μ.real s := by
  obtain ⟨V,hsV,ho,hv⟩ := sᶜ.exists_isOpen_lt_of_lt (μ := μ)
    (ENNReal.ofReal (μ.real sᶜ + δ))
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ _)).mpr (lt_add_of_pos_right _ hd))
  obtain ⟨f,hf₀,hf₁,hf⟩ := exists_continuous_zero_one_of_isClosed hs.isClosed_compl
    ho.isClosed_compl (disjoint_compl_right_iff_subset.mpr hsV)
  have hi := f.continuous.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  refine ⟨f,hf,fun x hx => hf₀ hx,?_,?_⟩
  · have hl (x : M) : Vᶜ.indicator (fun _ => (1:ℝ)) x ≤ f x := by
      by_cases hx : x ∈ Vᶜ
      · rw [indicator_of_mem hx,show f x = 1 from hf₁ hx]
      rw [indicator_of_notMem hx]
      exact (hf x).1
    have h := integral_mono ((integrable_const _).indicator ho.measurableSet.compl) hi hl
    rw [integral_indicator_const _ ho.measurableSet.compl,smul_eq_mul,
      measureReal_compl ho.measurableSet,probReal_univ] at h
    have h' : μ.real V < μ.real sᶜ+δ := ENNReal.toReal_lt_of_lt_ofReal hv
    rw [measureReal_compl hs.measurableSet,probReal_univ] at h'
    rw [mean_apply]
    linarith
  have hl (x : M) : f x ≤ s.indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact (hf x).2
    rw [indicator_of_notMem hx,show f x = 0 from hf₀ hx]
  rw [mean_apply]
  apply (integral_mono hi ((integrable_const _).indicator hs.measurableSet) hl).trans_eq
  rw [integral_indicator_const _ hs.measurableSet,smul_eq_mul,mul_one]

theorem split_mean [μ.OuterRegular] [NullSingletonClass μ] {m : ℝ} (hm : |m| < 1) :
    ∃ P : C(M,ℝ) →L[ℝ] ℝ × ℝ, (∀ b, ‖P b‖ ≤ ‖b‖) ∧
      (∀ b, (1+m)/2 * (P b).1 + (1-m)/2 * (P b).2 = mean μ b) ∧
      ∀ ε : ℝ, 0 < ε → ∃ b : C(M,ℝ), ‖b‖ ≤ 1 ∧ mean μ b = m ∧ ‖P b - (1,-1)‖ ≤ ε := by
  let p := (1+m)/2
  let q := (1-m)/2
  have hp : 0 < p := by unfold p; linarith [(abs_lt.mp hm).1]
  have hq : 0 < q := by unfold q; linarith [(abs_lt.mp hm).2]
  have hpq : p + q = 1 := by unfold p q; ring
  have hmp : m = p - q := by unfold p q; ring
  obtain ⟨s,ho,hs⟩ := measure_split_open μ hp.le (by rw [probReal_univ]; linarith)
  have hs' : μ.real sᶜ = q := by rw [measureReal_compl ho.measurableSet,hs,probReal_univ]; linarith
  obtain ⟨L,hL,hL'⟩ := part_average μ hs hp
  obtain ⟨R,hR,hR'⟩ := part_average μ hs' hq
  have he (b) : p * L b + q * R b = mean μ b := by
    rw [hL',hR',mean_apply]
    exact integral_add_compl ho.measurableSet
      (b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  refine ⟨L.prod R,fun b => max_le (hL b) (hR b),he,?_⟩
  intro ε hε
  obtain ⟨f,hf,hfix,hl,hu⟩ := inner_bump μ ho (δ := ε*p*q/2) (by positivity)
  rw [hs] at hl hu
  let a := (p-mean μ f)/(1-mean μ f)
  have hd : 0 < 1-mean μ f := by linarith
  have ha : a * (1-mean μ f) = p-mean μ f := div_mul_cancel₀ _ hd.ne'
  have h₁ : 0 ≤ a := div_nonneg (sub_nonneg.mpr hu) hd.le
  have h₂ : a ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have h₃ : 2*a ≤ ε*p := by
    apply le_of_mul_le_mul_right _ hq
    have hq' : q ≤ 1-mean μ f := by linarith
    linarith only [ha,hl,mul_le_mul_of_nonneg_left hq' h₁]
  let b : C(M,ℝ) := (2*(1-a)) • f + (2*a-1) • (1:C(M,ℝ))
  have hb (x) : b x = 2*(1-a)*f x + (2*a-1) := by
    simp only [b,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
      smul_eq_mul,mul_one]
  have hn : ‖b‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    rw [Real.norm_eq_abs,hb,abs_le]
    have h : 0 ≤ 1-a := by linarith
    constructor <;> linarith [mul_nonneg h (hf x).1,mul_le_mul_of_nonneg_left (hf x).2 h]
  have hm' : mean μ b = m := by
    unfold b
    rw [map_add,map_smul,map_smul,mean_one,smul_eq_mul,smul_eq_mul]
    linarith
  have hr : R b = 2*a-1 := by
    apply mul_left_cancel₀ hq.ne'
    rw [hR',setIntegral_congr_fun ho.measurableSet.compl (g := fun _ => 2*a-1)
      (fun x hx => by rw [hb,hfix x hx]; ring),setIntegral_const,smul_eq_mul,hs']
  refine ⟨b,hn,hm',?_⟩
  rw [Prod.norm_def,max_le_iff]
  constructor
  · change ‖L b - 1‖ ≤ ε
    have hv := he b
    rw [hr,hm'] at hv
    have hu : L b ≤ 1 := (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (hL b).trans hn)
    rw [Real.norm_eq_abs,abs_le]
    refine ⟨?_,by linarith⟩
    apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_left (show q ≤ 1 by linarith) h₁]
  change ‖R b - (-1)‖ ≤ ε
  rw [hr,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left (show p ≤ 1 by linarith) hε.le]

#print axioms split_mean
end Winter.Numerical
