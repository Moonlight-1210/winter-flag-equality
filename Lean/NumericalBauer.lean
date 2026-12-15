import NumericalRetraction
import Mathlib.MeasureTheory.Measure.Prokhorov
/-!
The probability simplex of a compact space and its weak-star realization
as the closed convex hull of point evaluations. The parametrization is
affine and a homeomorphism whenever all continuous data on the boundary
can be prescribed. No closure assumption on the range of restriction
is needed for this direction.
-/
noncomputable section
open Set MeasureTheory
namespace Winter.Numerical.States
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M N : Type*} [TopologicalSpace M] [CompactSpace M]
    [TopologicalSpace N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
    (D : X →ₗᵢ[ℝ] C(M,ℝ)) (j : C(N,M))

omit [TopologicalSpace N] [CompactSpace N] [T2Space N] [BorelSpace N] in
def mix (μ ν : ProbabilityMeasure N) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    ProbabilityMeasure N :=
  ⟨ENNReal.ofReal a • μ.toMeasure + ENNReal.ofReal b • ν.toMeasure,⟨by
    rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,measure_univ,measure_univ,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add ha hb,h,ENNReal.ofReal_one]⟩⟩

def bary (μ : ProbabilityMeasure N) : WeakDual ℝ X :=
  StrongDual.toWeakDual ((mean μ.toMeasure).comp
    ((ContinuousMap.compCLM ℝ ℝ j).comp D.toContinuousLinearMap))

omit [T2Space N] in
theorem bary_apply (μ : ProbabilityMeasure N) (x : X) :
    bary D j μ x = ∫ z, D x (j z) ∂μ.toMeasure :=
  mean_apply μ.toMeasure ((D x).comp j)

omit [T2Space N] in
theorem bary_continuous : Continuous (bary D j) := by
  apply WeakDual.continuous_of_continuous_eval
  intro x
  simp only [bary_apply]
  exact ProbabilityMeasure.continuous_integral_continuousMap ((D x).comp j)

omit [T2Space N] in
theorem bary_mix (μ ν : ProbabilityMeasure N) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    bary D j (mix μ ν ha hb h) = a • bary D j μ + b • bary D j ν := by
  apply WeakDual.toStrongDual.injective
  apply ContinuousLinearMap.ext
  intro x
  change bary D j (mix μ ν ha hb h) x = weakEval x (a • bary D j μ + b • bary D j ν)
  rw [bary_apply,map_add,map_smul,map_smul]
  change (∫ z, D x (j z) ∂(ENNReal.ofReal a • μ.toMeasure + ENNReal.ofReal b • ν.toMeasure)) =
      a • bary D j μ x + b • bary D j ν x
  have hi (ρ : Measure N) [IsFiniteMeasure ρ] : Integrable (fun z => D x (j z)) ρ :=
    ((D x).comp j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add_measure ((hi μ.toMeasure).smul_measure ENNReal.ofReal_ne_top) ((hi ν.toMeasure).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,bary_apply,bary_apply]

omit [T2Space N] in
theorem bary_mem (μ : ProbabilityMeasure N) : bary D j μ ∈ hull D (range j) := by
  by_contra hn
  obtain ⟨l,t,hl,ht⟩ := geometric_hahn_banach_closed_point
    ((convex_convexHull ℝ (point D '' range j)).closure) isClosed_closure hn
  obtain ⟨x,rfl⟩ := weakEval_surj l
  have h (z) : D x (j z) ≤ t := (hl _ (point_hull D (mem_range_self z))).le
  apply ht.not_ge
  change bary D j μ x ≤ t
  rw [bary_apply]
  apply (integral_mono
    (((D x).comp j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _) h).trans_eq
  simp

theorem bary_onto : range (bary D j) = hull D (range j) := by
  refine Subset.antisymm (range_subset_iff.mpr (bary_mem D j)) ?_
  apply closure_minimal _ (isCompact_range (bary_continuous D j)).isClosed
  apply convexHull_min
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    refine ⟨⟨Measure.dirac z,inferInstance⟩,?_⟩
    apply WeakDual.toStrongDual.injective
    apply ContinuousLinearMap.ext
    intro x
    change bary D j ⟨Measure.dirac z,inferInstance⟩ x = D x (j z)
    rw [bary_apply]
    exact integral_dirac _ z
  rintro _ ⟨μ,rfl⟩ _ ⟨ν,rfl⟩ a b ha hb h
  exact ⟨_,bary_mix D j μ ν ha hb h⟩

omit [T2Space N] in
theorem bary_injective [HasOuterApproxClosed N]
    (h : ∀ f : C(N,ℝ), ∃ x, ∀ z, D x (j z) = f z) : Function.Injective (bary D j) := by
  intro μ ν hμ
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  obtain ⟨x,hx⟩ := h f.toContinuousMap
  have hh : bary D j μ x = bary D j ν x := congrArg (weakEval x) hμ
  simp only [bary_apply,hx] at hh
  exact hh




def Bauer (s : Set M) : Prop :=
  range j = s ∧ (hull D s).extremePoints ℝ = point D '' s ∧
    ∃ H : ProbabilityMeasure N ≃ₜ hull D s,
      (∀ μ x, (H μ).val x = ∫ z, D x (j z) ∂μ.toMeasure) ∧
      (∀ z, (H ⟨Measure.dirac z,inferInstance⟩).val = point D (j z)) ∧
      ∀ (μ ν : ProbabilityMeasure N) (a b : ℝ)
        (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1),
        (H (mix μ ν ha hb h)).val = a • (H μ).val + b • (H ν).val

theorem bauer [HasOuterApproxClosed N]
    (hi : Interpolates D) {s : Set M} (hs : range j = s)
    (h : ∀ f : C(N,ℝ), ∃ x, ∀ z, D x (j z) = f z) : Bauer D j s := by
  subst s
  refine ⟨rfl,?_,?_⟩
  · apply Subset.antisymm
    · exact milman ((isCompact_range j.continuous).image (continuous_point D))
        ((compact D).of_isClosed_subset isClosed_closure (hull_sub D))
    rintro _ ⟨x,hx,rfl⟩
    have he : point D x ∈ (K D).extremePoints ℝ := by rw [extreme_eq D hi]; exact mem_range_self _
    exact inter_extremePoints_subset_extremePoints_of_subset (hull_sub D) ⟨point_hull D hx,he⟩
  let F : ProbabilityMeasure N → hull D (range j) := fun μ => ⟨bary D j μ,bary_mem D j μ⟩
  have hb : Function.Bijective F := by
    refine ⟨fun _ _ he => bary_injective D j h (congrArg Subtype.val he),?_⟩
    rintro ⟨p,hp⟩
    rw [← bary_onto] at hp
    obtain ⟨μ,rfl⟩ := hp
    exact ⟨μ,rfl⟩
  let J := Equiv.ofBijective F hb
  have hj : Continuous J := (bary_continuous D j).subtype_mk _
  refine ⟨hj.homeoOfEquivCompactToT2,bary_apply D j,?_,
    fun μ ν a b ha hb hab => bary_mix D j μ ν ha hb hab⟩
  intro z
  apply WeakDual.toStrongDual.injective
  apply ContinuousLinearMap.ext
  intro x
  change bary D j ⟨Measure.dirac z,inferInstance⟩ x = D x (j z)
  rw [bary_apply]
  exact integral_dirac _ z

#print axioms bary_onto
#print axioms bary_injective
#print axioms bauer
end Winter.Numerical.States
