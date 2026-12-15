import NumericalInterpolation
import NumericalSimultaneous

/-!
Continuous functions with prescribed means, and arbitrary graph spaces
admitting local changes of mean zero. A single correction proportional
to 1 minus the peak suffices. No pair of disjoint supports is needed.
-/
noncomputable section
open Set MeasureTheory
namespace Winter.Numerical
variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]

def positiveSign : DensitySign M := ⟨fun _ => 1,measurable_const,fun _ => abs_one⟩

def mean := (positiveSign (M := M)).obs μ

omit [T2Space M] in
theorem mean_apply (b : C(M,ℝ)) : mean μ b = ∫ t, b t ∂μ := by
  unfold mean
  rw [DensitySign.obs_apply]
  change (∫ t, 1*b t ∂μ) = _
  simp

omit [T2Space M] in
theorem mean_one : mean μ 1 = 1 := by simp [mean_apply]

omit [T2Space M] in
theorem mean_const (c : ℝ) : mean μ (ContinuousMap.const M c) = c := by simp [mean_apply]

omit [T2Space M] in
theorem mean_le (b : C(M,ℝ)) : |mean μ b| ≤ ‖b‖ := by
  rw [← Real.norm_eq_abs]
  exact ((positiveSign (M := M)).bounded μ b).trans_eq (by rw [probReal_univ,one_mul])

theorem fixed_mean [μ.WeaklyRegular] [NullSingletonClass μ] [FirstCountableTopology M]
    {s : Set M} (hs : s.Finite) (f : s → ℝ) (hf : ∀ x, |f x| ≤ 1)
    {c : ℝ} (hc : |c| < 1) :
    ∃ u : C(M,ℝ), ‖u‖ ≤ 1 ∧ (∀ x : s, u x = f x) ∧
      (∀ x ∉ s, |u x| < 1) ∧ mean μ u = c := by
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
  have h : StrictOn μ positiveSign s a c := by
    apply prescribe μ positiveSign hs.isClosed hs.isGδ ha'
    rw [measureReal_compl hs.isClosed.measurableSet,hm,probReal_univ,sub_zero,
      setIntegral_measure_zero _ (hs.measure_zero μ),sub_zero]
    exact hc
  obtain ⟨u,hu,hfix,hu',ht'⟩ := h
  refine ⟨u,hu,fun x => (hfix x.property).trans ?_,hu',ht'⟩
  exact congrArg (fun b : C(s,ℝ) => b x) he

private theorem corrected_tilt {f m t a d ε : ℝ}
    (hf : |f| ≤ 1-3*ε) (hm : |m| ≤ 1) (ht : |t| ≤ 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hd : |d| ≤ ε)
    (hh : a*|f-m| ≤ (1-a)*ε) : |f+(t-m)*(a-d*(1-a))| ≤ 1 := by
  have h₀ := sub_nonneg.mpr ha.2
  have h₁ : |t-m| * |d| ≤ 2*ε :=
    mul_le_mul (by linarith [abs_sub t m]) hd (abs_nonneg _) (by norm_num)
  have hv : |f - (t-m)*d| ≤ 1-ε := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith
  rw [show f+(t-m)*(a-d*(1-a)) = (1-a)*(f-(t-m)*d)+a*t+a*(f-m) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg h₀]
  linarith [mul_le_mul_of_nonneg_left hv h₀,mul_le_mul_of_nonneg_left ht ha.1]

theorem zero_mean_line [μ.OuterRegular] [NullSingletonClass μ] (p : M)
    {F : C(M,ℝ)} (hf : ‖F‖ < 1) :
    ∃ b : C(M,ℝ), mean μ b = 0 ∧ b p = 1 ∧
      ∀ t : ℝ, |t| ≤ 1 → ‖F + (t-F p) • b‖ ≤ 1 := by
  let ε := (1-‖F‖)/3
  have he : 0 < ε := by unfold ε; linarith
  have he' : ε ≤ 1 := by unfold ε; linarith [norm_nonneg F]
  have hp : SmallPeaks (mean μ) := peaks_of_domination μ (positiveSign.dominated μ)
  obtain ⟨a,hp',hma,hb⟩ := tilt_peak hp F p he
  rw [Real.norm_eq_abs] at hma
  let d := mean μ a / (1-mean μ a)
  have hden : 1/2 ≤ 1-mean μ a := by linarith [le_abs_self (mean μ a)]
  have hpos : 0 < 1-mean μ a := by linarith
  have hd : |d| ≤ ε := by
    unfold d
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
    linarith [mul_le_mul_of_nonneg_left hden he.le]
  let b := a - d • (1-a)
  refine ⟨b,?_,?_,?_⟩
  · unfold b d
    rw [map_sub,map_smul,map_sub,mean_one,smul_eq_mul,div_mul_cancel₀ _ hpos.ne',sub_self]
  · simp [b,hp']
  intro t ht
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro y
  rw [Real.norm_eq_abs]
  have hF (z : M) : |F z| ≤ ‖F‖ := by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _
  exact corrected_tilt (by unfold ε; linarith [hF y] : |F y| ≤ 1-3*ε)
    ((hF p).trans hf.le) ht (hb y).1 hd (hb y).2

section Family
variable {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype J]
    {R : X →L[ℝ] (J → C(M,ℝ))} {q : I → StrongDual ℝ X}

/-- Functions of mean zero on any one copy can be inserted without
changing the scalar observations or the other copies. -/
def MeanClosed (R : X →L[ℝ] (J → C(M,ℝ))) (q : I → StrongDual ℝ X) : Prop :=
  ∀ (j : J) (b : C(M,ℝ)), mean μ b = 0 →
    ∃ z : X, R z j = b ∧ (∀ k, k ≠ j → R z k = 0) ∧ ∀ i, q i z = 0

def fiberEval (R : X →L[ℝ] (J → C(M,ℝ))) (j : J) (p : M) : StrongDual ℝ X :=
  (ContinuousMap.evalCLM ℝ p).comp ((ContinuousLinearMap.proj j).comp R)

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem fiber_le (hn : Norming R q) (j : J) (p : M) (x : X) :
    |fiberEval R j p x| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact ((R x j).norm_coe_le_norm p).trans
    ((norm_le_pi_norm (R x) j).trans (((hn _ _).mp le_rfl).1))

variable [μ.OuterRegular] [NullSingletonClass μ]
    (hn : Norming R q) (hfill : MeanClosed μ R q)

include hn hfill in
theorem mean_hull (j : J) (p : M) {x : X} (hx : ‖x‖ < 1) :
    x ∈ convexHull ℝ (saturated (fiberEval R j p)) := by
  have hf : ‖R x j‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm _ j)
    ((((hn _ _).mp le_rfl).1).trans_lt hx)
  obtain ⟨b,hb,hp,hline⟩ := zero_mean_line μ p hf
  obtain ⟨z,hz,hz',hzq⟩ := hfill j b hb
  let m := R x j p
  have hm : -1 ≤ m ∧ m ≤ 1 := abs_le.mp ((fiber_le hn j p x).trans hx.le)
  have hs (t : ℝ) (ht : |t| = 1) : x + (t-m) • z ∈ saturated (fiberEval R j p) := by
    constructor
    · apply (hn _ _).mpr
      constructor
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro k
        rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply]
        by_cases he : k = j
        · rw [he,hz]
          exact hline t ht.le
        rw [hz' k he,smul_zero,add_zero]
        exact (norm_le_pi_norm _ k).trans (((hn _ _).mp hx.le).1)
      intro i
      rw [map_add,map_smul,hzq,smul_zero,add_zero]
      exact ((hn _ _).mp hx.le).2 i
    change |R (x+(t-m) • z) j p| = 1
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,hz,ContinuousMap.add_apply,
      ContinuousMap.smul_apply,hp,smul_eq_mul,mul_one]
    unfold m
    rwa [add_sub_cancel]
  have h := convex_convexHull ℝ (saturated (fiberEval R j p))
    (subset_convexHull ℝ _ (hs 1 abs_one)) (subset_convexHull ℝ _ (hs (-1) (by norm_num)))
    (show 0 ≤ (1+m)/2 by linarith) (show 0 ≤ (1-m)/2 by linarith) (by ring)
  exact (show ((1+m)/2) • (x+(1-m) • z) + ((1-m)/2) • (x+(-1-m) • z) = x by module) ▸ h

include hn hfill in
theorem mean_base (T : X →L[ℝ] X) : ‖R.comp T‖ ≤ radius T := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (radius_nonneg _)
  intro x hx
  rw [pi_norm_le_iff_of_nonneg (radius_nonneg _)]
  intro j
  rw [ContinuousMap.norm_le _ (radius_nonneg _)]
  intro p
  have hf : ‖fiberEval R j p‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro y hy
    rw [Real.norm_eq_abs]
    exact (fiber_le hn j p y).trans_eq hy
  have hu : Metric.ball (0:X) 1 ⊆ convexHull ℝ (saturated (fiberEval R j p)) :=
    fun y hy => mean_hull μ hn hfill j p (by simpa using hy)
  have hv := closure_mono hu
  rw [closure_ball _ one_ne_zero] at hv
  rw [Real.norm_eq_abs]
  exact closure_bound T hf (hv (by simpa using hx.le))

end Family
#print axioms fixed_mean
#print axioms zero_mean_line
#print axioms mean_base
end Winter.Numerical
