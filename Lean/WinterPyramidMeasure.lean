import WinterCap
import WinterChart
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
Pyramid volume in an arbitrary linear height chart. The cone over a compact
base need not be convex. The determinant computation handles zero height as
well. All Haar normalizations are explicit.
-/
noncomputable section
open Set Module MeasureTheory WinterCap
open scoped Pointwise
namespace Winter.Chart
variable {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

def pyramid (C : V ≃ₗ[ℝ] ℝ × U) (T : Set U) (v : V) : Set V :=
  {z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ y ∈ T, z = (1-t) • v + t • (C.symm (0,y))}

private def tilt (w : ℝ × U) : (ℝ × U) →ₗ[ℝ] ℝ × U :=
  LinearMap.transvection (LinearMap.fst ℝ ℝ U) (-1 - w.1,-w.2)

private theorem tilt_apply (w : ℝ × U) (t : ℝ) (y : U) :
    w + tilt w (t,t • y) = (1-t) • w + t • ((0:ℝ),y) := by
  rw [tilt,LinearMap.transvection.apply]
  apply Prod.ext
  · simp; ring
  simp only [Prod.snd_add,Prod.smul_snd,LinearMap.fst_apply,smul_neg,sub_smul,one_smul]
  simp [sub_eq_add_neg,add_comm,add_left_comm]

private def tiltedCap (w : ℝ × U) (T : Set U) : Set (ℝ × U) :=
  (fun z => w + z) '' (tilt w '' cap T)

private theorem pyramid_image (C : V ≃ₗ[ℝ] ℝ × U) (T : Set U) (v : V) :
    pyramid C T v = C.symm '' tiltedCap (C v) T := by
  ext z
  constructor
  · rintro ⟨t,ht,y,hy,rfl⟩
    refine ⟨_,⟨_,⟨(t,t • y),⟨ht,mem_smul_set.mpr ⟨y,hy,rfl⟩⟩,rfl⟩,rfl⟩,?_⟩
    simp only [tilt_apply,map_add,map_smul,LinearEquiv.symm_apply_apply]
  rintro ⟨_,⟨_,⟨⟨t,b⟩,⟨ht,hb⟩,rfl⟩,rfl⟩,rfl⟩
  obtain ⟨y,hy,he⟩ := mem_smul_set.mp (show b ∈ t • T from hb)
  subst b
  refine ⟨t,ht,y,hy,?_⟩
  simp only [tilt_apply,map_add,map_smul,LinearEquiv.symm_apply_apply]

variable [FiniteDimensional ℝ U] {T : Set U}

private theorem compact_tiltedCap (w : ℝ × U) (hT : IsCompact T) :
    IsCompact (tiltedCap w T) :=
  ((compact_sections hT isCompact_Icc continuous_id).image
    (tilt w).continuous_of_finiteDimensional).image (continuous_const.add continuous_id)

theorem compact_pyramid (C : V ≃ₗ[ℝ] ℝ × U) (v : V) (hT : IsCompact T) :
    IsCompact (pyramid C T v) := by
  rw [pyramid_image]
  exact (compact_tiltedCap _ hT).image C.symm.toLinearMap.continuous_of_finiteDimensional

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace U] [BorelSpace U]
  (μ : Measure V) [μ.IsAddHaarMeasure] (ν : Measure U) [ν.IsAddHaarMeasure]

private theorem measure_tiltedCap (w : ℝ × U) (hT : IsCompact T) :
    (volume.prod ν).real (tiltedCap w T) =
      |w.1| * ν.real T / (↑(finrank ℝ U) + 1) := by
  have hd : LinearMap.det (tilt w) = -w.1 := by
    rw [tilt,LinearMap.transvection.det,LinearMap.fst_apply]
    ring
  rw [tiltedCap,measureReal_def,image_add_left,measure_preimage_add,
    Measure.addHaar_image_linearMap,hd,abs_neg,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),← measureReal_def,measureReal_cap ν hT,mul_div_assoc]

omit [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] in
theorem measure_pyramid (C : V ≃ₗ[ℝ] ℝ × U) (v : V) (hT : IsCompact T)
    (hv : 0 < (C v).1) {c : ℝ}
    (h : ∀ K : Set (ℝ × U), μ.real (C.symm '' K) = c * (volume.prod ν).real K) :
    μ.real (pyramid C T v) = c * ((C v).1 * ν.real T / (↑(finrank ℝ U) + 1)) := by
  rw [pyramid_image,h,measure_tiltedCap ν _ hT,abs_of_pos hv]

/-- Canonical chart form, including the apex on the base hyperplane. -/
theorem measure_pyramid_abs (C : V ≃ₗ[ℝ] ℝ × U) (v : V) (hT : IsCompact T) :
    μ.real (pyramid C T v) = jac ν μ C * (|(C v).1| * ν.real T / (↑(finrank ℝ U) + 1)) := by
  have hm : Measurable C := C.toLinearMap.continuous_of_finiteDimensional.measurable
  have hs := (compact_tiltedCap (C v) hT).measurableSet
  rw [pyramid_image,LinearEquiv.image_symm_eq_preimage,measureReal_def,
    ← Measure.map_apply hm hs,jac_eq ν μ C,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (jac_pos ν μ C).le,
    ← measureReal_def,measure_tiltedCap ν _ hT]

theorem measure_pyramid_jac (C : V ≃ₗ[ℝ] ℝ × U) (v : V) (hT : IsCompact T)
    (hv : 0 < (C v).1) :
    μ.real (pyramid C T v) = jac ν μ C * ((C v).1 * ν.real T / (↑(finrank ℝ U) + 1)) := by
  rw [measure_pyramid_abs μ ν C v hT,abs_of_pos hv]

#print axioms compact_pyramid
#print axioms measure_pyramid
#print axioms measure_pyramid_abs
#print axioms measure_pyramid_jac
end Winter.Chart
