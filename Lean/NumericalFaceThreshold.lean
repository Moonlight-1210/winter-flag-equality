import NumericalMean

/-! A linear extension with a prescribed mean and a quantitative
nonattainment test. The compact set may have positive measure. -/
noncomputable section
open Set MeasureTheory
namespace Winter.Numerical
variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    {s : Set M}

omit [T2Space M] in
private theorem cutoff_bound {b f : C(M,ℝ)} (hb : ∀ x, 0 ≤ b x) (hf : ‖f‖ ≤ 1) :
    |mean μ (b*f)| ≤ mean μ b := by
  rw [mean_apply,mean_apply]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((b*f).continuous.abs.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (b.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
  intro x
  change |(b*f) x| ≤ b x
  rw [ContinuousMap.mul_apply,abs_mul,abs_of_nonneg (hb x)]
  exact mul_le_of_le_one_right (hb x) (by rw [← Real.norm_eq_abs]; exact (f.norm_coe_le_norm x).trans hf)

theorem cutoff_with_mean [μ.WeaklyRegular] (hs : IsClosed s) (hg : IsGδ s)
    {p : ℝ} (hp : μ.real s < p) :
    ∃ b : C(M,ℝ), (∀ x, x ∈ s ↔ b x = 1) ∧ (∀ x, b x ∈ Icc (0:ℝ) 1) ∧ mean μ b < p := by
  obtain ⟨U,hu,ho,hm⟩ := s.exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal p)
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ _)).mpr hp)
  obtain ⟨b,he,hz,_,hb⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ
    hs.isCompact hg ho.isClosed_compl (disjoint_compl_right_iff_subset.mpr hu)
  refine ⟨b,fun x => by rw [he]; rfl,hb,?_⟩
  apply lt_of_le_of_lt _ (ENNReal.toReal_lt_of_lt_ofReal hm)
  rw [mean_apply]
  change (∫ x, b x ∂μ) ≤ μ.real U
  have hh (x) : b x ≤ U.indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (hb x).2
    rw [indicator_of_notMem hx,show b x = 0 from hz hx]
  apply (integral_mono (b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((integrable_const _).indicator ho.measurableSet) hh).trans_eq
  rw [integral_indicator_const _ ho.measurableSet,smul_eq_mul,mul_one]

omit [T2Space M] in
/-- A strict bound whenever the prescribed negative part touches the
closure of its complement. Sharpness uses full support, not atomlessness. -/
theorem mean_strict [μ.IsOpenPosMeasure] (hs : IsClosed s)
    (hc : (s ∩ closure sᶜ).Nonempty) {f : C(M,ℝ)} {K : ℝ} (hf : ‖f‖ ≤ K)
    (ha : ∀ x ∈ s, f x = -1) : mean μ f < (1 - μ.real s)*K - μ.real s := by
  have hi := f.continuous.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hl (x : M) : f x ≤ K := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact (f.norm_coe_le_norm x).trans hf
  have ho : IsOpen {x | f x < K} := isOpen_lt f.continuous continuous_const
  obtain ⟨x,hx,hx'⟩ := hc
  have hu : ({x | f x < K} ∩ sᶜ).Nonempty := mem_closure_iff.mp hx' _ ho (by
    change f x < K
    rw [ha x hx]
    linarith [norm_nonneg f])
  have hv : 0 < ∫ x in sᶜ, K - f x ∂μ := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (show 0 ≤ᵐ[μ.restrict sᶜ] (fun x => K - f x) from
        Filter.Eventually.of_forall fun z => sub_nonneg.mpr (hl z))
      ((integrable_const _).sub hi).integrableOn).mpr
    exact lt_of_lt_of_le ((ho.inter hs.isOpen_compl).measure_pos μ hu)
      (measure_mono (fun _ h => ⟨(sub_pos.mpr h.1).ne',h.2⟩))
  have he : (∫ z in s, f z ∂μ) = -μ.real s := by
    rw [setIntegral_congr_fun hs.measurableSet (g := fun _ => (-1:ℝ)) ha,
      setIntegral_const,smul_eq_mul]
    ring
  rw [integral_sub (integrable_const _) hi.integrableOn,setIntegral_const,smul_eq_mul,
    measureReal_compl hs.measurableSet,probReal_univ] at hv
  rw [mean_apply,← integral_add_compl hs.measurableSet hi,he]
  linarith

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- One linear operator, common to all data, realizes the prescribed
linear mean while agreeing with the given functions on a closed set. -/
theorem linear_fixed_mean [μ.WeaklyRegular] (hs : IsClosed s) (hg : IsGδ s)
    (D : X →L[ℝ] C(M,ℝ)) (B : StrongDual ℝ X)
    (hd : ‖D‖ ≤ 1) {κ K : ℝ} (hb : ‖B‖ ≤ κ) (hk : 1 ≤ K)
    (hp : κ + μ.real s < (1 - μ.real s)*K) :
    ∃ T : X →L[ℝ] C(M,ℝ), ‖T‖ ≤ K ∧ ∀ x,
      EqOn (T x) (D x) s ∧ mean μ (T x) = B x ∧
      (‖x‖ ≤ 1 → ∀ p ∉ s, |T x p| < K) := by
  have hκ : 0 ≤ κ := (norm_nonneg _).trans hb
  have hK : 0 < K := zero_lt_one.trans_le hk
  have hq : μ.real s < (K-κ)/(K+1) := by rw [lt_div_iff₀ (by positivity)]; linarith
  obtain ⟨b,he,hh,hm⟩ := cutoff_with_mean μ hs hg hq
  rw [lt_div_iff₀ (by positivity)] at hm
  have hlt : mean μ b < 1 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ K+1 by positivity)
    linarith only [hm,hκ]
  have hden := sub_pos.mpr hlt
  let P := (ContinuousLinearMap.mul ℝ C(M,ℝ) b).comp D
  let c := (1-mean μ b)⁻¹ • (B - (mean μ).comp P)
  let T := P + c.smulRight (1-b)
  have val (x) (z) : T x z = b z * D x z + c x * (1-b z) := rfl
  have hc (x) (hx : ‖x‖ ≤ 1) : |c x| < K := by
    have h₁ : |B x| ≤ κ := by
      rw [← Real.norm_eq_abs]
      exact (B.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hb)
    have h₂ : ‖D x‖ ≤ 1 :=
      (D.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hd)
    have h₃ := cutoff_bound μ (b := b) (fun z => (hh z).1) h₂
    change |(1-mean μ b)⁻¹ * (B x - mean μ (b*D x))| < K
    rw [abs_mul,abs_of_pos (inv_pos.mpr hden),inv_mul_lt_iff₀ hden]
    apply (abs_sub _ _).trans_lt
    linarith
  have hfix (x) : EqOn (T x) (D x) s := by
    intro z hz
    rw [val,(he z).mp hz]
    ring
  have hout (x) (hx : ‖x‖ ≤ 1) (z) (hz : z ∉ s) : |T x z| < K := by
    have hd' : |D x z| ≤ K := by
      rw [← Real.norm_eq_abs]
      exact ((D x).norm_coe_le_norm z).trans ((D.le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hx).trans (hd.trans hk)))
    have hh' := sub_pos.mpr ((hh z).2.lt_of_ne (mt (he z).mpr hz))
    rw [val]
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul,abs_mul,abs_of_nonneg (hh z).1,abs_of_pos hh']
    linarith only [mul_le_mul_of_nonneg_left hd' (hh z).1, mul_lt_mul_of_pos_right (hc x hx) hh']
  refine ⟨T,?_,fun x => ⟨hfix x,?_,hout x⟩⟩
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm hK.le
    intro x hx
    rw [ContinuousMap.norm_le _ hK.le]
    intro z
    by_cases hz : z ∈ s
    · rw [hfix x hz]
      exact ((D x).norm_coe_le_norm z).trans ((D.le_opNorm _).trans (by rw [hx,mul_one]; exact hd.trans hk))
    rw [Real.norm_eq_abs]
    exact (hout x hx.le z hz).le
  change mean μ (P x + c x • (1-b)) = _
  rw [map_add,map_smul,map_sub,mean_one,smul_eq_mul]
  change mean μ (P x) + ((1-mean μ b)⁻¹ * (B x - mean μ (P x))) * (1-mean μ b) = _
  field_simp
  ring

/-- With one extremal datum the operator threshold is exact. In
particular equality in the scalar inequality is insufficient. -/
theorem linear_fixed_mean_iff [μ.WeaklyRegular] [μ.IsOpenPosMeasure]
    (hs : IsClosed s) (hg : IsGδ s) (hc : (s ∩ closure sᶜ).Nonempty)
    (D : X →L[ℝ] C(M,ℝ)) (B : StrongDual ℝ X)
    (hd : ‖D‖ ≤ 1) {κ K : ℝ} (hb : ‖B‖ ≤ κ) (hk : 1 ≤ K)
    (hw : ∃ x : X, ‖x‖ ≤ 1 ∧ (∀ p ∈ s, D x p = -1) ∧ B x = κ) :
    (∃ T : X →L[ℝ] C(M,ℝ), ‖T‖ ≤ K ∧ ∀ x, EqOn (T x) (D x) s ∧ mean μ (T x) = B x)
      ↔ κ + μ.real s < (1 - μ.real s)*K := by
  constructor
  · rintro ⟨T,hT,he⟩
    obtain ⟨x,hx,ha,hx'⟩ := hw
    have hb' : ‖T x‖ ≤ K := (T.le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hT)
    have h := mean_strict μ hs hc hb' (fun z hz => ((he x).1 hz).trans (ha z hz))
    rw [(he x).2,hx'] at h
    linarith
  intro hp
  obtain ⟨T,hT,he⟩ := linear_fixed_mean μ hs hg D B hd hb hk hp
  exact ⟨T,hT,fun x => ⟨(he x).1,(he x).2.1⟩⟩

#print axioms mean_strict
#print axioms linear_fixed_mean
#print axioms linear_fixed_mean_iff
end Winter.Numerical
