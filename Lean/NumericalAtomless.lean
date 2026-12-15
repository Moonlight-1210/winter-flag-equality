import NumericalSplit
import Mathlib.MeasureTheory.Function.ContinuousMapDense
/-!
The graph of integration against a signed measure τ μ, where τ is a
measurable sign and μ has null singletons. The two different signs in
the proof are the density τ and a second sign σ of zero integral.
The split, dual norms, gap estimate and optimal rank-one infimum are
proved for the actual continuous-function space with graph norm.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace Winter.Numerical
variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]

structure DensitySign (A : Type*) [MeasurableSpace A] where
  val : A → ℝ
  measurable : Measurable val
  mag : ∀ x, |val x| = 1

namespace DensitySign

instance : CoeFun (DensitySign M) (fun _ => M → ℝ) := ⟨DensitySign.val⟩

instance : Mul (DensitySign M) :=
  ⟨fun f g => ⟨fun t => f t * g t, f.measurable.mul g.measurable,
    fun t => by rw [abs_mul,f.mag,g.mag,mul_one]⟩⟩

instance : Neg (DensitySign M) :=
  ⟨fun f => ⟨fun t => -f t,f.measurable.neg,fun t => by rw [abs_neg,f.mag]⟩⟩

omit [TopologicalSpace M] [CompactSpace M] [T2Space M] [BorelSpace M] in
@[simp] theorem mul_apply (f g : DensitySign M) (x : M) : (f * g) x = f x * g x := rfl
omit [TopologicalSpace M] [CompactSpace M] [T2Space M] [BorelSpace M] in
@[simp] theorem neg_apply (f : DensitySign M) (x : M) : (-f) x = -f x := rfl

omit [T2Space M] in
theorem balanced [μ.OuterRegular] [NullSingletonClass μ] :
    ∃ σ : DensitySign M, (∫ t, σ t ∂μ) = 0 := by
  have h : 0 ≤ μ.real univ := measureReal_nonneg
  obtain ⟨U,ho,he⟩ := measure_split_open μ (a := μ.real univ/2) (by linarith) (by linarith)
  let s := U.indicator (fun _ => (1:ℝ))
  have hm : Measurable s := measurable_const.indicator ho.measurableSet
  have hi : Integrable s μ := (integrable_const _).indicator ho.measurableSet
  have hm' : ∀ x, |2*s x-1| = 1 := by
    intro x
    by_cases hx : x ∈ U <;> norm_num [s,hx]
  let σ : DensitySign M := ⟨fun x => 2*s x-1,(measurable_const.mul hm).sub measurable_const,hm'⟩
  refine ⟨σ,?_⟩
  change (∫ x, 2*s x-1 ∂μ) = _
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const]
  have hs : (∫ x, s x ∂μ) = μ.real U := by
    unfold s
    rw [integral_indicator_const _ ho.measurableSet,smul_eq_mul,mul_one]
  rw [hs,he,smul_eq_mul]
  ring

variable (τ : DensitySign M)

omit [TopologicalSpace M] [CompactSpace M] [T2Space M] [BorelSpace M] in
theorem integral_exists : Integrable τ.val μ :=
  Integrable.of_bound τ.measurable.aestronglyMeasurable 1
    (Eventually.of_forall (fun t => by rw [Real.norm_eq_abs,τ.mag]))

omit [T2Space M] in
theorem mul_integrable (b : C(M,ℝ)) : Integrable (fun t => τ t * b t) μ :=
  (b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).bdd_mul
    τ.measurable.aestronglyMeasurable
    (Eventually.of_forall (fun t => show ‖τ t‖ ≤ 1 by rw [Real.norm_eq_abs,τ.mag]))

omit [CompactSpace M] [T2Space M] [BorelSpace M] [IsFiniteMeasure μ] in
theorem dominated (b : C(M,ℝ)) : ‖∫ t, τ t * b t ∂μ‖ ≤ ∫ t, |b t| ∂μ := by
  apply (norm_integral_le_integral_norm _).trans
  simp only [Real.norm_eq_abs,abs_mul,τ.mag,one_mul,le_refl]

omit [T2Space M] in
theorem bounded (b : C(M,ℝ)) : ‖∫ t, τ t * b t ∂μ‖ ≤ μ.real univ * ‖b‖ := by
  apply (dominated μ τ b).trans
  have hi := b.continuous.abs.integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hle : ∀ t, |b t| ≤ ‖b‖ := fun t => by
    rw [← Real.norm_eq_abs]
    exact b.norm_coe_le_norm t
  exact (integral_mono hi (integrable_const _) hle).trans_eq (by rw [integral_const,smul_eq_mul])

def obs : StrongDual ℝ C(M,ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun b => ∫ t, τ t * b t ∂μ
      map_add' := by
        intro b c
        simp only [ContinuousMap.add_apply,mul_add]
        exact integral_add (τ.mul_integrable μ b) (τ.mul_integrable μ c)
      map_smul' := by
        intro r b
        change (∫ t, τ t * (r*b t) ∂μ) = r * ∫ t, τ t * b t ∂μ
        simp only [mul_left_comm (τ _) r]
        exact integral_const_mul _ _ }
    (μ.real univ) (τ.bounded μ)

omit [T2Space M] in
theorem obs_apply (b : C(M,ℝ)) : τ.obs μ b = ∫ t, τ t * b t ∂μ := rfl

private theorem clip_error {a : ℝ} (ha : |a| = 1) (u : ℝ) :
    1-a*min 1 (max (-1) u) ≤ ‖a-u‖ := by
  rw [Real.norm_eq_abs]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ha with h|h
  · rw [h,one_mul]
    exact (sub_le_sub_left (show min 1 u ≤ min 1 (max (-1) u) from
      min_le_min_left _ (le_max_right _ _)) 1).trans (by
      rcases le_total u 1 with h'|h'
      · rw [min_eq_right h']
        exact le_abs_self _
      rw [min_eq_left h',sub_self]
      exact abs_nonneg _)
  rw [h,neg_one_mul,sub_neg_eq_add]
  have hh : 1 + max (-1) u ≤ |-1-u| := by
    rw [add_max]
    exact max_le (by simp) (by linarith [neg_le_abs (-1-u)])
  exact (add_le_add_right (min_le_right _ _) _).trans hh

theorem obs_norm [μ.WeaklyRegular] : ‖τ.obs μ‖ = μ.real univ := by
  apply le_antisymm ((τ.obs μ).opNorm_le_bound measureReal_nonneg (τ.bounded μ))
  by_contra! h
  obtain ⟨g,hg,hg'⟩ := (τ.integral_exists μ).exists_boundedContinuous_integral_sub_le
    (ε := (μ.real univ - ‖τ.obs μ‖)/2) (by linarith)
  let b : C(M,ℝ) := ⟨fun t => min 1 (max (-1) (g t)),by fun_prop⟩
  have hb : ‖b‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro t
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  have hs := integral_mono ((integrable_const (1:ℝ)).sub (τ.mul_integrable μ b))
    ((τ.integral_exists μ).sub hg').norm (fun t => clip_error (τ.mag t) (g t))
  change (∫ t, 1-τ t*b t ∂μ) ≤ ∫ t, ‖τ t-g t‖ ∂μ at hs
  rw [integral_sub (integrable_const _) (τ.mul_integrable μ b), integral_const,smul_eq_mul,
    mul_one,← obs_apply] at hs
  have hp := ((τ.obs μ).le_opNorm b).trans (mul_le_of_le_one_right (norm_nonneg _) hb)
  rw [Real.norm_eq_abs] at hp
  linarith [le_abs_self (τ.obs μ b)]



omit [T2Space M] in
theorem obs_sum (σ : DensitySign M) (hσ : (∫ t, σ t ∂μ) = 0)
    {b : C(M,ℝ)} (hb : ‖b‖ ≤ 1) :
    |(σ*τ).obs μ b + τ.obs μ b| ≤ μ.real univ := by
  rw [obs_apply,obs_apply,← integral_add ((σ*τ).mul_integrable μ b) (τ.mul_integrable μ b),
      ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hle (t : M) : ‖(σ*τ) t * b t + τ t * b t‖ ≤ σ t + 1 := by
    have hs := (abs_le.mp (σ.mag t).le).1
    rw [mul_apply,show σ t * τ t * b t + τ t * b t = (σ t + 1) * (τ t * b t) by ring,
      norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,τ.mag,one_mul,
      abs_of_nonneg (show 0 ≤ σ t + 1 by linarith)]
    exact mul_le_of_le_one_right (by linarith) ((b.norm_coe_le_norm t).trans hb)
  apply (integral_mono (((σ*τ).mul_integrable μ b).add (τ.mul_integrable μ b)).norm
    ((σ.integral_exists μ).add (integrable_const (1:ℝ))) hle).trans_eq
  change (∫ t, σ t + 1 ∂μ) = _
  rw [integral_add (σ.integral_exists μ) (integrable_const _),hσ,zero_add,integral_const,
    smul_eq_mul,mul_one]

omit [T2Space M] in
theorem obs_gap (σ : DensitySign M) (hσ : (∫ t, σ t ∂μ) = 0)
    {b : C(M,ℝ)} (hb : ‖b‖ ≤ 1) :
    |(σ*τ).obs μ b| + |τ.obs μ b| ≤ μ.real univ := by
  have h₁ := abs_le.mp (τ.obs_sum μ σ hσ hb)
  have h₂ := abs_le.mp (τ.obs_sum μ (-σ) (by simp only [neg_apply, integral_neg, hσ, neg_zero]) hb)
  have he : (-σ*τ).obs μ b = -(σ*τ).obs μ b := by
    simp only [obs_apply,mul_apply,neg_apply,neg_mul,integral_neg]
  rw [he] at h₂
  rw [abs_eq_max_neg,abs_eq_max_neg]
  rcases max_choice ((σ*τ).obs μ b) (-((σ*τ).obs μ b)) with h|h <;>
    rcases max_choice (τ.obs μ b) (-(τ.obs μ b)) with k|k <;>
      rw [h,k] <;> linarith

theorem normalized_obs [μ.WeaklyRegular] (h : 0 < μ.real univ) :
    ‖(μ.real univ)⁻¹ • τ.obs μ‖ = 1 := by
  exact (norm_smul_of_nonneg (inv_pos.mpr h).le (τ.obs μ)).trans (by
    rw [obs_norm,inv_mul_cancel₀ h.ne'])

end DensitySign

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : X →L[ℝ] C(M,ℝ)} {q : StrongDual ℝ X}

omit [T2Space M] [BorelSpace M] [MeasurableSpace M] in
/-- Transfer a norm-one witness from the original sup norm to the graph
norm. A near-norming sequence eventually satisfies the extra inequality. -/
theorem transfer_witness (hnorm : ∀ x : X, ‖x‖ = max ‖R x‖ |q x|)
    (hsurj : Function.Surjective R) {w : StrongDual ℝ C(M,ℝ)} (hw : ‖w‖ = 1)
    {d : ℝ} (hd : 0 < d)
    (hgap : ∀ x, ‖R x‖ ≤ 1 → |w (R x)| + d*|q x| ≤ 1) :
    ‖w.comp R‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro x hx
    exact (w.le_opNorm (R x)).trans
      (by rw [hw,one_mul]; exact (le_max_left _ _).trans_eq ((hnorm _).symm.trans hx))
  by_contra! h
  obtain ⟨y,hy,hy'⟩ := near_norm w hw (max ‖w.comp R‖ (1-d)) (max_lt h (by linarith))
  obtain ⟨x,rfl⟩ := hsurj y
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hy'
  have hm : |q x| ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hd).mp
    linarith [le_abs_self (w (R x)),hgap x hy]
  have hx : ‖x‖ ≤ 1 := by rw [hnorm]; exact max_le hy hm
  have hc := ((w.comp R).le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  rw [Real.norm_eq_abs,ContinuousLinearMap.comp_apply] at hc
  exact h₁.not_ge ((le_abs_self _).trans hc)

theorem signed_graph_exact [μ.WeaklyRegular] [NullSingletonClass μ] [Nontrivial X]
    (τ : DensitySign M) (hA : 1 < μ.real univ)
    (hnorm : ∀ x : X, ‖x‖ = max ‖R x‖ |q x|) (hsurj : Function.Surjective R)
    (hgraph : ∀ x, q x = ∫ t, τ t * R x t ∂μ) :
    index X = max (μ.real univ)⁻¹ (1-(μ.real univ)⁻¹) ∧
    rankOneIndex X = max (μ.real univ)⁻¹ (1-(μ.real univ)⁻¹) := by
  obtain ⟨σ,hσ⟩ := DensitySign.balanced μ
  let d := (μ.real univ)⁻¹
  let w := d • (σ*τ).obs μ
  have hpos : 0 < μ.real univ := zero_lt_one.trans hA
  have hd : 0 < d := inv_pos.mpr hpos
  have hgap (x : X) (hx : ‖R x‖ ≤ 1) : |w (R x)| + d*|q x| ≤ 1 := by
    rw [hgraph]
    change |d*((σ*τ).obs μ (R x))| + d*|τ.obs μ (R x)| ≤ 1
    rw [abs_mul,abs_of_pos hd,← mul_add]
    exact (mul_le_mul_of_nonneg_left (τ.obs_gap μ σ hσ hx) hd.le).trans_eq
      (inv_mul_cancel₀ hpos.ne')
  have hw := transfer_witness hnorm hsurj ((σ*τ).normalized_obs μ hpos) hd hgap
  exact graph_domination_exact μ hnorm hw
    (fun x hx => hgap x ((le_max_left _ _).trans ((hnorm x).symm.le.trans hx)))
    hsurj (τ.normalized_obs μ hpos) hd (inv_lt_one_of_one_lt₀ hA) hgraph (τ.dominated μ)


section ScalarGraph
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : StrongDual ℝ Y)

def discrepancy : Y × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ Y ℝ - f.comp (ContinuousLinearMap.fst ℝ Y ℝ)

abbrev ScalarGraph := ↥(LinearMap.ker (discrepancy f).toLinearMap)

namespace ScalarGraph
instance [CompleteSpace Y] : CompleteSpace (ScalarGraph f) :=
  (discrepancy f).isClosed_ker.isComplete.completeSpace_coe

def base : ScalarGraph f →L[ℝ] Y :=
  (ContinuousLinearMap.fst ℝ Y ℝ).comp (LinearMap.ker (discrepancy f).toLinearMap).subtypeL

def extra : StrongDual ℝ (ScalarGraph f) :=
  (ContinuousLinearMap.snd ℝ Y ℝ).comp (LinearMap.ker (discrepancy f).toLinearMap).subtypeL

theorem onto : Function.Surjective (base f) := fun y => ⟨⟨(y,f y),sub_self (f y)⟩,rfl⟩

theorem norm_graph (x : ScalarGraph f) : ‖x‖ = max ‖base f x‖ |extra f x| := by
  rw [← Real.norm_eq_abs]
  exact Prod.norm_def x.val

theorem value (x : ScalarGraph f) : extra f x = f (base f x) := sub_eq_zero.mp x.property

end ScalarGraph
end ScalarGraph

/-- Exact numerical index and exact rank-one index of the actual closed
graph in C(M,ℝ) × ℝ. Its norm is the inherited maximum norm. -/
theorem atomless [μ.WeaklyRegular] [NullSingletonClass μ]
    (τ : DensitySign M) (hA : 1 < μ.real univ) :
    index (ScalarGraph (τ.obs μ)) = max (μ.real univ)⁻¹ (1-(μ.real univ)⁻¹) ∧
    rankOneIndex (ScalarGraph (τ.obs μ)) = max (μ.real univ)⁻¹ (1-(μ.real univ)⁻¹) := by
  have hm : Nonempty M := by
    by_contra! h
    have he : (univ : Set M) = ∅ := by simpa using h
    rw [he,measureReal_empty] at hA
    linarith
  have h' : Nontrivial (ScalarGraph (τ.obs μ)) := (ScalarGraph.onto (τ.obs μ)).nontrivial
  exact signed_graph_exact μ τ hA (ScalarGraph.norm_graph _) (ScalarGraph.onto _)
    (ScalarGraph.value _)

#print axioms DensitySign.balanced
#print axioms DensitySign.obs_norm
#print axioms DensitySign.obs_gap
#print axioms signed_graph_exact
#print axioms atomless
end Winter.Numerical


