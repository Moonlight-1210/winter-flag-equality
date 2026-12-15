import NumericalAtomless
import Mathlib.Topology.TietzeExtension
/-!
Strict interpolation is possible on some closed sets of positive
measure. The exact obstruction for a prescribed function is a single
inequality involving the integral on the prescribed set. No
separability or countability assumptions are needed on the ambient
compact Hausdorff space.
-/
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace Winter.Numerical
variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    (τ : DensitySign M)

def StrictOn (s : Set M) (a : C(M,ℝ)) (t : ℝ) : Prop :=
  ∃ u : C(M,ℝ), ‖u‖ ≤ 1 ∧ EqOn u a s ∧ (∀ x ∉ s, |u x| < 1) ∧ τ.obs μ u = t

omit [T2Space M] in
private theorem small_support {U : Set M} (ho : IsOpen U)
    {b : C(M,ℝ)} (hb : ∀ x, b x ∈ Icc (0:ℝ) 1) (hz : EqOn b 0 Uᶜ)
    {g : C(M,ℝ)} (hg : ‖g‖ ≤ 1) :
    |τ.obs μ (b*g)| ≤ μ.real U := by
  rw [← Real.norm_eq_abs]
  apply (τ.dominated μ _).trans
  have hi := (b*g).continuous.abs.integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hh (x : M) : |(b*g) x| ≤ U.indicator (fun _ => (1:ℝ)) x := by
    rw [ContinuousMap.mul_apply]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx,abs_mul,abs_of_nonneg (hb x).1,← Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (hb x).1 ((g.norm_coe_le_norm _).trans hg)).trans (hb x).2
    rw [indicator_of_notMem hx,show b x = 0 from hz hx,zero_mul,abs_zero]
  apply (integral_mono hi ((integrable_const (1:ℝ)).indicator ho.measurableSet) hh).trans_eq
  rw [integral_indicator_const _ ho.measurableSet,smul_eq_mul,mul_one]

omit [T2Space M] in
private theorem split_obs {s : Set M} (hs : MeasurableSet s)
    {u a : C(M,ℝ)} (h : EqOn u a s) :
    τ.obs μ u = (∫ x in s, τ x * a x ∂μ) + τ.obs (μ.restrict sᶜ) u := by
  rw [DensitySign.obs_apply, DensitySign.obs_apply, ← integral_add_compl hs (τ.mul_integrable μ u)]
  refine congrArg (· + _) (setIntegral_congr_fun hs ?_)
  intro x hx
  exact congrArg (τ x * ·) (h hx)

omit [T2Space M] in
theorem strict_bound {s : Set M} (hs : MeasurableSet s) (hm : 0 < μ.real sᶜ)
    {a : C(M,ℝ)} {t : ℝ} (ht : StrictOn μ τ s a t) :
    |t - ∫ x in s, τ x * a x ∂μ| < μ.real sᶜ := by
  obtain ⟨u,_,hu,hu',rfl⟩ := ht
  rw [split_obs μ τ hs hu,add_sub_cancel_left,← Real.norm_eq_abs]
  apply (τ.dominated (μ.restrict sᶜ) u).trans_lt
  have hi := u.continuous.abs.integrable_of_hasCompactSupport
    (μ := μ.restrict sᶜ) (HasCompactSupport.of_compactSpace _)
  have he : 0 < ∫ x in sᶜ, 1-|u x| ∂μ := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (show 0 ≤ᵐ[μ.restrict sᶜ] (fun x => 1-|u x|) from
        (ae_restrict_mem hs.compl).mono (fun x hx => sub_nonneg.mpr (hu' x hx).le))
      ((integrable_const _).sub hi)).mpr
    have hsub : sᶜ ⊆ Function.support (fun x => 1-|u x|) ∩ sᶜ := fun x hx =>
      ⟨(sub_pos.mpr (hu' x hx)).ne',hx⟩
    exact lt_of_lt_of_le (lt_of_le_of_ne bot_le
      ((measureReal_ne_zero_iff (measure_ne_top μ _)).mp hm.ne').symm) (measure_mono hsub)
  rw [integral_sub (integrable_const _) hi,setIntegral_const,smul_eq_mul,mul_one] at he
  exact sub_pos.mp he

private theorem scalar_mix {a b c g : ℝ}
    (ha : |a| ≤ 1) (hb : b ∈ Icc (0:ℝ) 1) (hc : |c| < 1) (hg : |g| ≤ 1)
    (hb' : b ≠ 1) : |b*a+c*(g-b*g)| < 1 := by
  rw [show g-b*g = (1-b)*g by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg (sub_nonneg.mpr hb.2)]
  have hp : 0 < 1-b := sub_pos.mpr (hb.2.lt_of_ne hb')
  have h₁ := mul_le_of_le_one_right hb.1 ha
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le hg) (abs_nonneg c)
  have h₃ := mul_lt_mul_of_pos_right hc hp
  linarith

theorem prescribe [μ.WeaklyRegular] {s : Set M} (hs : IsClosed s) (hg : IsGδ s)
    {a : C(M,ℝ)} (ha : ‖a‖ ≤ 1) {t : ℝ}
    (ht : |t - ∫ x in s, τ x * a x ∂μ| < μ.real sᶜ) :
    StrictOn μ τ s a t := by
  let α := ∫ x in s, τ x * a x ∂μ
  let ε := (μ.real sᶜ - |t-α|)/4
  have hε : 0 < ε := div_pos (sub_pos.mpr ht) (by norm_num)
  obtain ⟨U,hu,ho,hm⟩ := s.exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal (μ.real s + ε))
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ _)).mpr (lt_add_of_pos_right _ hε))
  have hu' : μ.real U < μ.real s + ε := ENNReal.toReal_lt_of_lt_ofReal hm
  obtain ⟨b,he,hz,_,hb⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ
    hs.isCompact hg ho.isClosed_compl (disjoint_compl_right_iff_subset.mpr hu)
  have he' (x : M) : x ∈ s ↔ b x = 1 := by rw [he]; rfl
  have hv : EqOn (b*a) a s := by
    intro x hx
    rw [ContinuousMap.mul_apply,(he' x).mp hx,one_mul]
  have hnear : |τ.obs μ (b*a) - α| < ε := by
    rw [split_obs μ τ hs.measurableSet hv]
    change |α + _ - α| < _
    rw [add_sub_cancel_left]
    apply (small_support (μ.restrict sᶜ) τ ho hb hz ha).trans_lt
    rw [measureReal_restrict_apply ho.measurableSet,← sdiff_eq,measureReal_sdiff hu hs.measurableSet]
    linarith
  obtain ⟨g,hg',hnear'⟩ := (τ.obs μ).exists_lt_apply_of_lt_opNorm
    (r := μ.real univ - ε) (by rw [τ.obs_norm μ]; linarith)
  rw [Real.norm_eq_abs] at hnear'
  let v := g - b*g
  have hbig : |t - τ.obs μ (b*a)| < |τ.obs μ v| := by
    have hv' : |τ.obs μ g| ≤ |τ.obs μ v| + |τ.obs μ (b*g)| := by
      simpa only [v,map_sub,sub_add_cancel] using abs_add_le (τ.obs μ v) (τ.obs μ (b*g))
    have h₂ : |t-τ.obs μ (b*a)| ≤ |t-α| + |τ.obs μ (b*a)-α| := by
      simpa only [sub_sub_sub_cancel_right] using abs_sub (t-α) (τ.obs μ (b*a)-α)
    have h₃ := small_support μ τ ho hb hz hg'.le
    have h₄ : 4*ε = μ.real univ - μ.real s - |t-α| := by
      unfold ε
      rw [measureReal_compl hs.measurableSet]
      ring
    linarith
  let c := (t-τ.obs μ (b*a)) / τ.obs μ v
  have hpos := (abs_nonneg _).trans_lt hbig
  have hc : |c| < 1 := by unfold c; rw [abs_div,div_lt_one hpos]; exact hbig
  let u := b*a + c • v
  have hval (x : M) : u x = b x * a x + c * (g x - b x * g x) := rfl
  have hfix : EqOn u a s := by
    intro x hx
    rw [hval,(he' x).mp hx]
    ring
  have hlt (x : M) (hx : x ∉ s) : |u x| < 1 := by
    rw [hval]
    apply scalar_mix _ (hb x) hc _ (mt (he' x).mpr hx)
    · rw [← Real.norm_eq_abs]
      exact (a.norm_coe_le_norm x).trans ha
    rw [← Real.norm_eq_abs]
    exact (g.norm_coe_le_norm x).trans hg'.le
  refine ⟨u,?_,hfix,hlt,?_⟩
  · rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    by_cases hx : x ∈ s
    · rw [hfix hx]
      exact (a.norm_coe_le_norm x).trans ha
    rw [Real.norm_eq_abs]
    exact (hlt x hx).le
  unfold u c
  rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ (abs_pos.mp hpos),add_sub_cancel]



theorem prescribe_iff [μ.WeaklyRegular] {s : Set M} (hs : IsClosed s) (hg : IsGδ s)
    (hm : 0 < μ.real sᶜ) {a : C(M,ℝ)} (ha : ‖a‖ ≤ 1) {t : ℝ} :
    StrictOn μ τ s a t ↔ |t - ∫ x in s, τ x * a x ∂μ| < μ.real sᶜ :=
  ⟨strict_bound μ τ hs.measurableSet hm,prescribe μ τ hs hg ha⟩

/-- Strict interpolation, with the data on s given by the restriction
of a continuous unit-ball function. All continuous unit-ball data on
closed s have such restrictions by Tietze extension. -/
def FullInterpolation (s : Set M) : Prop :=
  ∀ a : C(M,ℝ), ‖a‖ ≤ 1 → ∀ t : ℝ, |t| ≤ 1 → StrictOn μ τ s a t

omit [T2Space M] in
private theorem restricted_bound (s : Set M) {a : C(M,ℝ)} (ha : ‖a‖ ≤ 1) :
    |∫ x in s, τ x * a x ∂μ| ≤ μ.real s := by
  rw [← Real.norm_eq_abs]
  have h := (τ.bounded (μ.restrict s) a).trans (mul_le_of_le_one_right measureReal_nonneg ha)
  rwa [measureReal_restrict_apply_univ] at h

omit [T2Space M] in
theorem FullInterpolation.limit {s : Set M} (h : FullInterpolation μ τ s)
    (hs : MeasurableSet s) (hm : 0 < μ.real sᶜ)
    {a : C(M,ℝ)} (ha : ‖a‖ ≤ 1) :
    1 + |∫ x in s, τ x * a x ∂μ| < μ.real sᶜ := by
  have h₁ := abs_lt.mp (strict_bound μ τ hs hm (h a ha 1 (by norm_num)))
  have h₂ := abs_lt.mp (strict_bound μ τ hs hm (h a ha (-1) (by norm_num)))
  rw [add_comm,← lt_sub_iff_add_lt,abs_lt]
  constructor <;> linarith

theorem FullInterpolation.threshold [μ.WeaklyRegular] {s : Set M}
    (h : FullInterpolation μ τ s) (hs : MeasurableSet s) :
    2 * μ.real s ≤ μ.real univ - 1 := by
  have hm : 0 < μ.real sᶜ := by
    by_contra! he
    obtain ⟨u,hu,hfix,_,heq⟩ := h 0 (by simp) 1 (by norm_num)
    rw [split_obs μ τ hs hfix,DensitySign.obs_apply] at heq
    simp only [ContinuousMap.zero_apply,mul_zero,integral_zero,zero_add] at heq
    have hb := restricted_bound μ τ sᶜ hu
    rw [heq, abs_one] at hb
    linarith
  have hA : μ.real univ ≤ 2 * μ.real sᶜ - 1 := by
    rw [← τ.obs_norm μ]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm
    · have he := h.limit μ τ hs hm (a := 0) (by simp)
      linarith [abs_nonneg (∫ x in s, τ x * (0:C(M,ℝ)) x ∂μ)]
    intro a ha
    rw [Real.norm_eq_abs,split_obs μ τ hs (show EqOn a a s from fun _ _ => rfl),DensitySign.obs_apply]
    apply (abs_add_le _ _).trans
    linarith [h.limit μ τ hs hm ha.le,restricted_bound μ τ sᶜ ha.le]
  rw [measureReal_compl hs] at hA
  linarith

theorem below_threshold [μ.WeaklyRegular] {s : Set M} (hs : IsClosed s) (hg : IsGδ s)
    (h : 2 * μ.real s < μ.real univ - 1) : FullInterpolation μ τ s := by
  intro a ha t ht
  apply prescribe μ τ hs hg ha
  rw [measureReal_compl hs.measurableSet]
  exact (abs_sub _ _).trans_lt (by linarith [restricted_bound μ τ s ha])

/-- At the critical mass, the uniform strict interpolation property is
equivalent to nonattainment of the norm of the restricted integral. -/
theorem critical [μ.WeaklyRegular] {s : Set M} (hs : IsClosed s) (hg : IsGδ s)
    (h : 2 * μ.real s = μ.real univ - 1) :
    FullInterpolation μ τ s ↔ ∀ a : C(M,ℝ), ‖a‖ ≤ 1 →
      |∫ x in s, τ x * a x ∂μ| < μ.real s := by
  have he : μ.real sᶜ = 1 + μ.real s := by rw [measureReal_compl hs.measurableSet]; linarith
  constructor
  · intro hf a ha
    have hm : 0 < μ.real sᶜ := he.symm ▸ add_pos_of_pos_of_nonneg zero_lt_one measureReal_nonneg
    linarith [hf.limit μ τ hs.measurableSet hm ha]
  intro hf a ha t ht
  apply prescribe μ τ hs hg ha
  exact (abs_sub _ _).trans_lt (by linarith [hf a ha])

def StrictFinite (L : StrongDual ℝ C(M,ℝ)) : Prop :=
  ∀ (s : Set M), s.Finite → ∀ f : s → ℝ, (∀ x, |f x| ≤ 1) → ∀ t : ℝ, |t| ≤ 1 →
    ∃ u : C(M,ℝ), ‖u‖ ≤ 1 ∧ (∀ x : s, u x = f x) ∧
      (∀ x ∉ s, |u x| < 1) ∧ L u = t

theorem finite_interpolation [FirstCountableTopology M] [μ.WeaklyRegular] [NullSingletonClass μ]
    (hA : 1 < μ.real univ) : StrictFinite (τ.obs μ) := by
  intro s hs f hf t ht
  have hi : Finite s := hs.to_subtype
  let F : C(s,ℝ) := ⟨f,continuous_of_discreteTopology⟩
  obtain ⟨a,ha,he⟩ := F.exists_restrict_eq_forall_mem_of_closed
    (t := Icc (-1:ℝ) 1) (fun x => abs_le.mp (hf x)) ⟨0,by norm_num⟩ hs.isClosed
  have ha' : ‖a‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (ha x)
  have hm : μ.real s = 0 := by rw [measureReal_def,hs.measure_zero μ,ENNReal.toReal_zero]
  obtain ⟨u,hu,hfix,hu',ht'⟩ := below_threshold μ τ hs.isClosed hs.isGδ (by linarith)
    a ha' t ht
  refine ⟨u,hu,fun x => (hfix x.property).trans ?_,hu',ht'⟩
  exact congrArg (fun b : C(s,ℝ) => b x) he

#print axioms prescribe_iff
#print axioms FullInterpolation.threshold
#print axioms critical
#print axioms finite_interpolation
end Winter.Numerical
