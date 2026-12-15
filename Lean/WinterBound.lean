import WinterEquality
import WinterMakai
import WinterEuclidean

/-! Full-dimensional Euclidean realization of the flag inequality and
its equality criterion by interval-preserving affine extension. -/
noncomputable section
open scoped Classical Pointwise RealInnerProductSpace
open Set Module MeasureTheory Winter.DualSpace WinterCap
namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S T : Finset E}

namespace Makai

def affValues (S T : Finset E) : (ℝ × E) →ₗ[ℝ] (polytope S).Space T where
  toFun p := (polytope S).rep T (fun x => p.1 + ⟪x,p.2⟫)
    ⟨(innerₗ E).flip p.2,p.1,fun x => add_comm _ _⟩
  map_add' p q := by
    apply Subtype.ext
    funext i
    change p.1 + q.1 + ⟪i.val,p.2+q.2⟫ = p.1 + ⟪i.val,p.2⟫ + (q.1 + ⟪i.val,q.2⟫)
    rw [inner_add_right]
    ring
  map_smul' a p := by
    apply Subtype.ext
    funext i
    change a * p.1 + ⟪i.val,a • p.2⟫ = a * (p.1 + ⟪i.val,p.2⟫)
    rw [real_inner_smul_right,mul_add]

theorem val_aff (S : Finset E) {i} (hi : i ∈ T) (p : ℝ × E) :
    (polytope S).valAt T i (affValues S T p) = p.1 + ⟪i,p.2⟫ := by
  rw [Cloud.at_mem hi]
  rfl

variable [FiniteDimensional ℝ E]

theorem chart_exists (S : Finset E) (ht : affineSpan ℝ (T : Set E) = ⊤) :
    ∃ C : (polytope S).Space T ≃ₗ[ℝ] ℝ × E, ∀ i ∈ T, ∀ v,
      (polytope S).valAt T i v = (C v).1 + eval i (C v).2 := by
  have hi : Function.Injective (affValues S T) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    have he (i) (hi : i ∈ T) : p.1 + ⟪i,p.2⟫ = 0 := by
      rw [← val_aff S hi,hp,map_zero]
    have h2 : p.2 = 0 := by
      apply separates_of_full ht
      intro i hi j hj
      change ⟪i,p.2⟫ = ⟪j,p.2⟫
      linarith [he i hi,he j hj]
    obtain ⟨i,hi⟩ := (affineSpan_nonempty ℝ).mp
      (show (affineSpan ℝ (T : Set E) : Set E).Nonempty from ⟨0,by rw [ht]; trivial⟩)
    exact Prod.ext (by simpa [h2] using he i hi) h2
  have hu : Function.Surjective (affValues S T) := by
    intro v
    obtain ⟨u,hu,rfl⟩ := Cloud.has_rep v
    obtain ⟨g,c,hg⟩ := (show u ∈ affineSpace E from hu)
    let l : StrongDual ℝ E := g.toContinuousLinearMap
    refine ⟨(c,(riesz E).symm l),Subtype.ext ?_⟩
    funext i
    change c + ⟪i.val,(riesz E).symm l⟫ = u i.val
    rw [hg,real_inner_comm,← riesz_apply,LinearEquiv.apply_symm_apply,add_comm]
    rfl
  let D := LinearEquiv.ofBijective (affValues S T) ⟨hi,hu⟩
  refine ⟨D.symm,?_⟩
  intro i hi v
  have he := val_aff S hi (D.symm v)
  change (polytope S).valAt T i (D (D.symm v)) = _ at he
  rw [D.apply_symm_apply] at he
  exact he

variable {A : Cloud E} (C : A.Space T ≃ₗ[ℝ] ℝ × E)
  (ha : ∀ i ∈ T, ∀ v, A.valAt T i v = (C v).1 + eval i (C v).2)
include ha

theorem cone_image :
    transpose C '' ((fun q : ℝ × E => (q.1,innerSL ℝ q.2)) '' homogeneous (T : Set E)) =
      A.evalCone T T := by
  let D := ((LinearEquiv.refl ℝ ℝ).prodCongr (riesz E)).trans (transpose C)
  rw [image_image]
  change D.toLinearMap '' homogeneous (T : Set E) = _
  rw [homogeneous,LinearMap.image_convexHull,image_insert_eq,map_zero,image_image]
  have he : (fun x => D.toLinearMap ((1:ℝ),x)) '' (T : Set E) = A.ev T '' (T : Set E) := by
    apply Set.image_congr
    intro x hx
    apply ContinuousLinearMap.ext
    intro v
    change 1 * (C v).1 + eval x (C v).2 = A.valAt T x v
    rw [ha x hx,one_mul]
  rw [he]
  rfl

variable [MeasurableSpace E] [BorelSpace E]

theorem cone_volume :
    A.primal T = (volume.prod volume).real (homogeneous (T : Set E)) /
      Chart.jac volume (A.haar T) C := by
  unfold Cloud.primal
  rw [← cone_image C ha]
  exact DualPair.euclidean_volume (A.dual_compatible T) C _

theorem effect_volume :
    (A.haar T).real (Shadow.body T (A.valAt T)) =
      Chart.jac volume (A.haar T) C * (volume.prod volume).real (effects (T : Set E) eval) := by
  have hm : Measurable C := C.toLinearMap.continuous_of_finiteDimensional.measurable
  rw [Chart.body_preimage T _ eval C ha,measureReal_def,
      ← Measure.map_apply hm effects_closed.measurableSet,
      Chart.jac_eq volume (A.haar T) C,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Chart.jac_pos volume (A.haar T) C).le]
  rfl

#print axioms chart_exists
#print axioms cone_volume
#print axioms effect_volume
end Makai
end Winter

namespace Winter
open Makai
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S : Finset E}

def W (K : Set E) : ℝ :=
  (↑((finrank ℝ E).factorial) : ℝ)^2 * volume.real K * volume.real (polar (K - K))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem generators_nonempty (hs : affineSpan ℝ (S : Set E) = ⊤) : S.Nonempty :=
  Finset.coe_nonempty.mp ((affineSpan_nonempty ℝ).mp ⟨0,by rw [hs]; trivial⟩)

private theorem mass_arith {k a b j : ℝ} (hj : 0 < j) :
    k * (a / j) * (j * b) = k * a * b := by field_simp

theorem mass_eq_W (hs : affineSpan ℝ (S : Set E) = ⊤) :
    (polytope S).mass (polytope S).primal (vertices S) = W (convexHull ℝ (S : Set E)) := by
  have ht : affineSpan ℝ (vertices S : Set E) = ⊤ := by
    rw [← affineSpan_convexHull,vertices_hull,affineSpan_convexHull,hs]
  obtain ⟨C,ha⟩ := chart_exists S ht
  have hd : (polytope S).rankV (vertices S) = finrank ℝ E + 1 := by
    rw [Cloud.rankV,C.finrank_eq,finrank_prod,finrank_self,add_comm]
  rw [Cloud.mass,hd,cone_volume C ha,effect_volume C ha,
      mass_arith (Chart.jac_pos volume ((polytope S).haar (vertices S)) C),
      volume_identity volume (vertices S).finite_toSet ht,vertices_hull]
  rfl

/-- The flag upper bound, with flags recursively counted using actual vertices. -/
theorem winter_bound (hs : affineSpan ℝ (S : Set E) = ⊤) :
    W (convexHull ℝ (S : Set E)) ≤ (polytope S).flags (vertices S) := by
  rw [← mass_eq_W hs]
  exact (polytope S).mass_bound (vertices_nonempty (generators_nonempty hs))

/-- Equality is equivalent to extending every affine effect on every
nonempty exposed face of the actual real hull, including the hull itself. -/
theorem winter_equality (hs : affineSpan ℝ (S : Set E) = ⊤) :
    W (convexHull ℝ (S : Set E)) = (polytope S).flags (vertices S) ↔
    ExtendsEffects (convexHull ℝ (S : Set E)) := by
  rw [← mass_eq_W hs]
  exact hull_mass_eq_iff (generators_nonempty hs)

#print axioms mass_eq_W
#print axioms winter_bound
#print axioms winter_equality
end Winter
