import NumericalInterpolation
import Mathlib.MeasureTheory.Constructions.UnitInterval
/-!
A continuum of exact indices with the same compact base and exact
finite interpolation. Each graph contains the constant functions.
The unit interval equipped with its usual probability is one concrete
choice of the common base.
-/
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace Winter.Numerical
variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    [μ.WeaklyRegular] [NullSingletonClass μ]

omit [T2Space M] in
theorem unital_sign (ν : Measure M) [IsFiniteMeasure ν] [ν.OuterRegular] [NullSingletonClass ν]
    (h : 1 ≤ ν.real univ) : ∃ τ : DensitySign M, τ.obs ν 1 = 1 := by
  obtain ⟨U,ho,he⟩ := measure_split_open ν (a := (ν.real univ+1)/2)
    (by linarith) (by linarith)
  let s := U.indicator (fun _ => (1:ℝ))
  have hm : Measurable s := measurable_const.indicator ho.measurableSet
  have hi : Integrable s ν := (integrable_const _).indicator ho.measurableSet
  have hm' : ∀ x, |2*s x-1| = 1 := by
    intro x
    by_cases hx : x ∈ U <;> norm_num [s,hx]
  let τ : DensitySign M := ⟨fun x => 2*s x-1,(measurable_const.mul hm).sub measurable_const,hm'⟩
  refine ⟨τ,?_⟩
  rw [DensitySign.obs_apply]
  simp only [ContinuousMap.one_apply,mul_one]
  change (∫ x, 2*s x-1 ∂ν) = _
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const]
  have hs : (∫ x, s x ∂ν) = ν.real U := by
    unfold s
    rw [integral_indicator_const _ ho.measurableSet,smul_eq_mul,mul_one]
  rw [hs,he,smul_eq_mul]
  ring

include μ in
theorem family [FirstCountableTopology M] {A : ℝ} (hA : 1 < A) :
    ∃ L : StrongDual ℝ C(M,ℝ), L 1 = 1 ∧ ‖L‖ = A ∧ StrictFinite L ∧
      index (ScalarGraph L) = max A⁻¹ (1-A⁻¹) ∧
      rankOneIndex (ScalarGraph L) = max A⁻¹ (1-A⁻¹) := by
  let ν := A.toNNReal • μ
  have he : ν.real univ = A := by
    unfold ν
    rw [measureReal_nnreal_smul_apply,Real.coe_toNNReal _ (by linarith),probReal_univ,mul_one]
  have hm : 1 < ν.real univ := he.symm ▸ hA
  have hn : NullSingletonClass ν := ⟨fun x => by simp [ν,Measure.smul_apply]⟩
  obtain ⟨τ,hτ⟩ := unital_sign ν hm.le
  have h := atomless ν τ hm
  rw [he] at h
  exact ⟨τ.obs ν,hτ,(τ.obs_norm ν).trans he,finite_interpolation ν τ hm,h⟩

theorem interval_family {r : ℝ} (hr : 1/2 ≤ r) (hr' : r < 1) :
    ∃ L : StrongDual ℝ C(unitInterval,ℝ), L 1 = 1 ∧ ‖L‖ = r⁻¹ ∧ StrictFinite L ∧
      index (ScalarGraph L) = r ∧ rankOneIndex (ScalarGraph L) = r := by
  have hp : 0 < r := by linarith
  have hi : 1 < r⁻¹ := (one_lt_inv₀ hp).mpr hr'
  have h := family (volume : Measure unitInterval) hi
  rw [inv_inv,max_eq_left (show 1-r ≤ r by linarith)] at h
  exact h

theorem interval_three_fifths :
    ∃ L : StrongDual ℝ C(unitInterval,ℝ), L 1 = 1 ∧ ‖L‖ = 5/3 ∧ StrictFinite L ∧
      index (ScalarGraph L) = 3/5 ∧ rankOneIndex (ScalarGraph L) = 3/5 := by
  rw [show (5:ℝ)/3 = ((3:ℝ)/5)⁻¹ by norm_num]
  exact interval_family (by norm_num) (by norm_num)

#print axioms unital_sign
#print axioms family
#print axioms interval_family
#print axioms interval_three_fifths
end Winter.Numerical
