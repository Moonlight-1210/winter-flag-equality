import WinterDualMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
The Riesz identification realizes the dual Haar normalization for Euclidean
space. In homogeneous coordinates the norm on the product can be the sup
norm, as only its linear and measure structures enter the computation.
-/
noncomputable section
open Set Module MeasureTheory MeasureTheory.Measure
open scoped Pointwise RealInnerProductSpace
namespace Winter.DualSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {ν : Measure V} [ν.IsAddHaarMeasure]
    {ν' : Measure (StrongDual ℝ V)} [ν'.IsAddHaarMeasure]

/-- It suffices to check the product of volumes on one pair of bases. -/
theorem of_basis {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ V) (p : Basis ι ℝ (StrongDual ℝ V))
    (hp : paired b p)
    (h : ν.real (parallelepiped b) * ν'.real (parallelepiped p) = 1) : DualPair ν ν' := by
  obtain ⟨η,hη,hn⟩ := exists_dual ν
  have hv := mul_left_cancel₀ (box_pos ν b).ne' (h.trans (hn b p hp).symm)
  have he := isAddLeftInvariant_eq_smul ν' η
  let k := addHaarScalarFactor ν' η
  have hh : ν'.real (parallelepiped p) = (k:ℝ) * η.real (parallelepiped p) := by
    rw [measureReal_def,he,Measure.smul_apply]
    change ((k:ENNReal) * η (parallelepiped p)).toReal = _
    rw [ENNReal.toReal_mul,ENNReal.coe_toReal]
    rfl
  have hk : k = 1 := by
    apply NNReal.eq
    change (k:ℝ) = 1
    exact mul_right_cancel₀ (box_pos η p).ne' (hh.symm.trans (hv.trans (one_mul _).symm))
  change ν' = (k:ENNReal) • η at he
  rw [hk,ENNReal.coe_one,one_smul] at he
  rw [he]
  intro κ _ _ d q hq
  exact hn d q hq

theorem map_image_real {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] (C : V ≃ₗ[ℝ] W) (μ : Measure V) (K : Set V) :
    (μ.map C).real (C '' K) = μ.real K := by
  have hm : MeasurableEmbedding C :=
    C.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [measureReal_def,hm.map_apply,C.injective.preimage_image]
  rfl

theorem of_isometry_basis {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ V) (T : V ≃ₗ[ℝ] StrongDual ℝ V)
    (hp : paired b (b.map T)) (h : ν (parallelepiped b) = 1) :
    DualPair ν (ν.map T) := by
  let _ : (ν.map T).IsAddHaarMeasure := T.toContinuousLinearEquiv.isAddHaarMeasure_map ν
  apply of_basis b (b.map T) hp
  have he : parallelepiped (b.map T) = T '' parallelepiped b :=
    (image_parallelepiped T.toLinearMap b).symm
  rw [he,map_image_real,measureReal_def,h,ENNReal.toReal_one,one_mul]

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def riesz : E ≃ₗ[ℝ] StrongDual ℝ E :=
  (InnerProductSpace.toDual ℝ E).toLinearEquiv

omit [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem riesz_apply (x y : E) : riesz E x y = ⟪x,y⟫ := rfl

theorem riesz_pair : DualPair (volume : Measure E) (volume.map (riesz E)) := by
  let b := stdOrthonormalBasis ℝ E
  intro κ _ _ d q hq
  refine of_isometry_basis b.toBasis (riesz E) ?_ b.volume_parallelepiped d q hq
  intro i j
  rw [Basis.map_apply,riesz_apply]
  change ⟪b i,b j⟫ = _
  simp [orthonormal_iff_ite.mp b.orthonormal,eq_comm]

def D : (ℝ × E) ≃ₗ[ℝ] StrongDual ℝ (ℝ × E) :=
  ((LinearEquiv.refl ℝ ℝ).prodCongr (riesz E)).trans
    (transpose (LinearEquiv.refl ℝ (ℝ × E)))

omit [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem D_apply (p q : ℝ × E) : D E p q = p.1*q.1 + ⟪p.2,q.2⟫ := rfl

theorem product_pair :
    DualPair (volume.prod (volume : Measure E))
      ((volume.prod volume).map (D E)) := by
  let b := stdOrthonormalBasis ℝ E
  let B := (Basis.singleton Unit ℝ).prod b.toBasis
  have hb : (volume.prod volume) (parallelepiped B) = 1 := by
    rw [← Basis.coe_parallelepiped]
    unfold B
    rw [Basis.prod_parallelepiped,TopologicalSpace.PositiveCompacts.coe_prod,
      Measure.prod_prod,Basis.coe_parallelepiped,parallelepiped_eq_sum_segment,
      Fintype.sum_unique,Basis.singleton_apply,segment_eq_Icc zero_le_one,
      Real.volume_Icc,sub_zero,ENNReal.ofReal_one,one_mul]
    exact b.volume_parallelepiped
  intro κ _ _ d q hq
  refine of_isometry_basis B (D E) ?_ hb d q hq
  intro i j
  rw [Basis.map_apply,D_apply]
  cases i <;> cases j <;> simp [B,Basis.prod_apply,orthonormal_iff_ite.mp b.orthonormal,eq_comm]



variable {E}

/-- Lift the ordinary Euclidean coordinates to a constant and a dual vector.
The domain is a product, with no Hilbertian structure required on the product. -/
theorem riesz_prod_image (K : Set (ℝ × E)) :
    (volume.prod (volume.map (riesz E))).real
      ((fun q : ℝ × E => (q.1,innerSL ℝ q.2)) '' K) =
    (volume.prod volume).real K := by
  let B := (LinearEquiv.refl ℝ ℝ).prodCongr (riesz E)
  have hm : (volume.prod (volume.map (riesz E))) = (volume.prod volume).map B := by
    have hh : Measurable (riesz E) :=
      (riesz E).toLinearMap.continuous_of_finiteDimensional.measurable
    have hm := Measure.map_prod_map (volume : Measure ℝ) (volume : Measure E)
      measurable_id hh
    rw [Measure.map_id] at hm
    exact hm
  rw [hm]
  exact map_image_real B _ K

theorem DualPair.euclidean_volume (h : DualPair ν ν')
    (C : V ≃ₗ[ℝ] ℝ × E) (K : Set (ℝ × E)) :
    ν'.real (transpose C '' ((fun q : ℝ × E => (q.1,innerSL ℝ q.2)) '' K)) =
      (volume.prod volume).real K / Chart.jac volume ν C := by
  let _ : (volume.map (riesz E)).IsAddHaarMeasure :=
    (riesz E).toContinuousLinearEquiv.isAddHaarMeasure_map volume
  rw [h.transpose_volume (μ' := volume.map (riesz E)) (riesz_pair E) C,
    riesz_prod_image]

#print axioms riesz_pair
#print axioms product_pair
#print axioms DualPair.euclidean_volume
end Winter.DualSpace



