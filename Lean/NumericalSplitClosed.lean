import NumericalSplitMean
/-!
Two-point compression for every mean, including the two endpoints.
At either endpoint one coordinate is evaluation at a support point.
The approximants have exactly the prescribed mean. They may have norm
slightly greater than one, as is necessary on a connected full support.
-/
noncomputable section
open Set MeasureTheory
namespace Winter.Numerical
variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]

omit [T2Space M] [BorelSpace M] in
private theorem mass_point : ∃ x : M, ∀ U : Set M, IsOpen U → x ∈ U → 0 < μ U := by
  by_contra! h
  choose V hv hx hz using h
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover V hv
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  have hm := (measure_mono (μ := μ) hF).trans (measure_biUnion_finset_le F V)
  have he (x : M) : μ (V x) = 0 := nonpos_iff_eq_zero.mp (hz x)
  simp [he] at hm

omit [T2Space M] in
private theorem at_mass_point {x : M} (hx : ∀ U : Set M, IsOpen U → x ∈ U → 0 < μ U)
    {b : C(M,ℝ)} (hb : ‖b‖ ≤ 1) (hm : |mean μ b| = 1) : mean μ b = b x := by
  have h (u : C(M,ℝ)) (hu : ‖u‖ ≤ 1) (h : mean μ u = 1) : u x = 1 := by
    have hle (z) : u z ≤ 1 := (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]; exact (u.norm_coe_le_norm z).trans hu)
    by_contra hn
    have hi := u.continuous.integrable_of_hasCompactSupport (μ := μ)
      (HasCompactSupport.of_compactSpace _)
    have hs := hx {z | u z < 1} (isOpen_lt u.continuous continuous_const) ((hle x).lt_of_ne hn)
    have hp : 0 < ∫ z, 1 - u z ∂μ := by
      apply (integral_pos_iff_support_of_nonneg
        (f := fun z => (1:ℝ) - u z) (fun z => sub_nonneg.mpr (hle z))
        ((integrable_const _).sub hi)).mpr
      exact hs.trans_le (measure_mono (fun z hz => (sub_pos.mpr hz).ne'))
    rw [integral_sub (integrable_const _) hi,← mean_apply,h] at hp
    simp at hp
  rcases (abs_eq zero_le_one).mp hm with h₁|h₁
  · rw [h₁,h b hb h₁]
  have h₂ := h (-b) (by rwa [norm_neg]) (by rw [map_neg,h₁,neg_neg])
  rw [ContinuousMap.neg_apply] at h₂
  linarith

private theorem virtual_observation [μ.OuterRegular] [NullSingletonClass μ] (p : M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : C(M,ℝ), ‖b‖ ≤ 1+ε ∧ mean μ b = 1 ∧ b p = -1 := by
  have h : SmallPeaks (mean μ) := peaks_of_domination μ (positiveSign.dominated μ)
  obtain ⟨u,hu,hr,hb⟩ := h p (ε/(2+ε)) (by positivity)
  have ht : mean μ u ≤ ε/(2+ε) := (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact hb u (fun z => ⟨(hr z).1,le_rfl⟩))
  rw [le_div_iff₀ (by positivity)] at ht
  have hm : 0 ≤ mean μ u := by rw [mean_apply]; exact integral_nonneg (fun z => (hr z).1)
  have hd : 0 < 1-mean μ u := by
    by_contra! hn
    linarith [mul_le_mul_of_nonneg_right (show 1 ≤ mean μ u by linarith) hε.le]
  let a := 2/(1-mean μ u)
  have ha : 0 < a := by unfold a; positivity
  have hl : a ≤ 2+ε := (div_le_iff₀ hd).mpr (by linarith)
  let b := a • (1-u) - 1
  refine ⟨b,?_,?_,by simp [b,hu]⟩
  · rw [ContinuousMap.norm_le _ (by positivity)]
    intro z
    change ‖a * (1-u z) - 1‖ ≤ _
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · linarith [mul_nonneg ha.le (sub_nonneg.mpr (hr z).2)]
    linarith [mul_nonneg ha.le (hr z).1]
  unfold b a
  rw [map_sub,map_smul,map_sub,mean_one,smul_eq_mul,div_mul_cancel₀ _ hd.ne']
  norm_num

private theorem endpoints_equal {m a b : ℝ} (hm : |m| < 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (he : |(1+m)/2 * a + (1-m)/2 * b| = 1) : a = b := by
  obtain ⟨hm₁,hm₂⟩ := abs_lt.mp hm
  have h₁ : 0 < 1+m := by linarith
  have h₂ : 0 < 1-m := by linarith
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  rcases (abs_eq zero_le_one).mp he with h|h
  · by_contra hn
    rcases lt_or_gt_of_ne hn with h'|h'
    · linarith [mul_lt_mul_of_pos_left (h'.trans_le hb₂) h₁,mul_le_mul_of_nonneg_left hb₂ h₂.le]
    linarith [mul_lt_mul_of_pos_left (h'.trans_le ha₂) h₂,mul_le_mul_of_nonneg_left ha₂ h₁.le]
  by_contra hn
  rcases lt_or_gt_of_ne hn with h'|h'
  · linarith [mul_lt_mul_of_pos_left (ha₁.trans_lt h') h₂,mul_le_mul_of_nonneg_left ha₁ h₁.le]
  linarith [mul_lt_mul_of_pos_left (hb₁.trans_lt h') h₁,mul_le_mul_of_nonneg_left hb₁ h₂.le]

theorem split_closed [μ.OuterRegular] [NullSingletonClass μ] {m : ℝ} (hm : |m| ≤ 1) :
    ∃ P : C(M,ℝ) →L[ℝ] ℝ × ℝ, (∀ b, ‖P b‖ ≤ ‖b‖) ∧
      (∀ b, (1+m)/2 * (P b).1 + (1-m)/2 * (P b).2 = mean μ b) ∧
      (∀ b, ‖b‖ ≤ 1 → |mean μ b| = 1 → (P b).1 = (P b).2) ∧
      ∀ ε : ℝ, 0 < ε → ∃ b : C(M,ℝ), ‖b‖ ≤ 1+ε ∧ mean μ b = m ∧ ‖P b - (1,-1)‖ ≤ ε := by
  rcases hm.lt_or_eq with hm|hm
  · obtain ⟨P,hP,he,h⟩ := split_mean μ hm
    refine ⟨P,hP,he,?_,?_⟩
    · intro b hb hmb
      have h₀ := (hP b).trans hb
      apply endpoints_equal hm
      · rw [← Real.norm_eq_abs]
        exact (norm_fst_le _).trans h₀
      · rw [← Real.norm_eq_abs]
        exact (norm_snd_le _).trans h₀
      rw [he,hmb]
    intro ε hε
    obtain ⟨b,hb,h',h''⟩ := h ε hε
    exact ⟨b,hb.trans (le_add_of_nonneg_right hε.le),h',h''⟩
  obtain ⟨x,hx⟩ := mass_point μ
  let F : StrongDual ℝ C(M,ℝ) := ContinuousMap.evalCLM ℝ x
  have hl (b) : ‖mean μ b‖ ≤ ‖b‖ := by rw [Real.norm_eq_abs]; exact mean_le μ b
  have hr (b) : ‖F b‖ ≤ ‖b‖ := b.norm_coe_le_norm x
  rcases (abs_eq zero_le_one).mp hm with rfl|rfl
  · refine ⟨(mean μ).prod F,fun b => max_le (hl b) (hr b),?_,
      fun _ hb h => at_mass_point μ hx hb h,?_⟩
    · intro b
      change (1+1)/2 * mean μ b + (1-1)/2 * b x = _
      ring
    intro ε hε
    obtain ⟨b,hb,h,h'⟩ := virtual_observation μ x hε
    refine ⟨b,hb,h,?_⟩
    change ‖(mean μ b,b x) - (1,-1)‖ ≤ ε
    rw [h,h',sub_self,norm_zero]
    exact hε.le
  refine ⟨F.prod (mean μ),fun b => max_le (hr b) (hl b),?_,
    fun _ hb h => (at_mass_point μ hx hb h).symm,?_⟩
  · intro b
    change (1+ -1)/2 * b x + (1- -1)/2 * mean μ b = _
    ring
  intro ε hε
  obtain ⟨b,hb,h,h'⟩ := virtual_observation μ x hε
  refine ⟨-b,by rwa [norm_neg],by rw [map_neg,h],?_⟩
  change ‖((-b) x,mean μ (-b)) - (1,-1)‖ ≤ ε
  rw [ContinuousMap.neg_apply,map_neg,h,h',neg_neg,sub_self,norm_zero]
  exact hε.le

#print axioms split_closed
end Winter.Numerical
