import WinterChart
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.LinearAlgebra.Dual.Basis

/-!
Dual Haar normalization in finite dimensions. Every pair of biorthogonal
bases must have reciprocal parallelotope volumes. The construction from
one basis is proved independent of the choice. No inner product is fixed.
-/
noncomputable section
open scoped Pointwise
open Set Module MeasureTheory MeasureTheory.Measure
namespace Winter.DualSpace

variable {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U]

/-- Transpose of a product chart. The real coordinate is self-dual. -/
def transpose (C : V ≃ₗ[ℝ] ℝ × U) :
    (ℝ × StrongDual ℝ U) ≃ₗ[ℝ] StrongDual ℝ V where
  toFun p := (p.1 • ContinuousLinearMap.fst ℝ ℝ U +
    p.2.comp (ContinuousLinearMap.snd ℝ ℝ U)).comp C.toContinuousLinearEquiv.toContinuousLinearMap
  invFun f := (f (C.symm (1,0)),
    (f.comp C.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (ContinuousLinearMap.inr ℝ ℝ U))
  left_inv := by
    rintro ⟨t,g⟩
    refine Prod.ext ?_ (ContinuousLinearMap.ext ?_)
    · change t * (C (C.symm (1,0))).1 + g (C (C.symm (1,0))).2 = t
      simp
    · intro x
      change t * (C (C.symm (0,x))).1 + g (C (C.symm (0,x))).2 = g x
      simp
  right_inv := by
    intro f
    apply ContinuousLinearMap.ext
    intro x
    change f (C.symm (1,0)) * (C x).1 + f (C.symm (0,(C x).2)) = f x
    rw [mul_comm,← smul_eq_mul,← map_smul,← map_add,← map_smul,← map_add]
    have hx : (C x).1 • ((1:ℝ),(0:U)) + (0,(C x).2) = C x := by
      exact Prod.ext (by simp) (by simp)
    rw [hx,C.symm_apply_apply]
  map_add' := by
    rintro ⟨t,f⟩ ⟨s,g⟩
    apply ContinuousLinearMap.ext
    intro x
    change (t+s)*(C x).1+(f (C x).2+g (C x).2) =
      (t*(C x).1+f (C x).2)+(s*(C x).1+g (C x).2)
    ring
  map_smul' := by
    rintro t ⟨s,g⟩
    apply ContinuousLinearMap.ext
    intro x
    change (t*s)*(C x).1+t*g (C x).2 = t*(s*(C x).1+g (C x).2)
    ring

@[simp] theorem transpose_apply (C : V ≃ₗ[ℝ] ℝ × U) (p : ℝ × StrongDual ℝ U) (v : V) :
    transpose C p v = p.1 * (C v).1 + p.2 (C v).2 := rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def paired (b : Basis ι ℝ V) (p : Basis ι ℝ (StrongDual ℝ V)) : Prop :=
  ∀ i j, p i (b j) = if j = i then 1 else 0

def star (b : Basis ι ℝ V) : Basis ι ℝ (StrongDual ℝ V) :=
  b.dualBasis.map LinearMap.toContinuousLinearMap

theorem paired_star (b : Basis ι ℝ V) : paired b (star b) :=
  fun i j => b.dualBasis_apply_self i j

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace U] [BorelSpace U]

def DualPair (ν : Measure V) (ν' : Measure (StrongDual ℝ V)) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ V) (p : Basis ι ℝ (StrongDual ℝ V)), paired b p →
    ν.real (parallelepiped b) * ν'.real (parallelepiped p) = 1

variable {ν : Measure V} [ν.IsAddHaarMeasure]
    {ν' : Measure (StrongDual ℝ V)} [ν'.IsAddHaarMeasure]

omit [DecidableEq ι] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem box_pos (ν : Measure V) [ν.IsAddHaarMeasure] (b : Basis ι ℝ V) :
    0 < ν.real (parallelepiped b) := by
  have hp := isOpen_interior.measure_pos ν b.parallelepiped.interior_nonempty
  exact ENNReal.toReal_pos (ne_of_gt (hp.trans_le (measure_mono interior_subset)))
    b.parallelepiped.isCompact.measure_ne_top

private theorem invariant (b c : Basis ι ℝ V) (p q : Basis ι ℝ (StrongDual ℝ V))
    (hp : paired b p) (hq : paired c q)
    (hu : ν.real (parallelepiped b) * ν'.real (parallelepiped p) = 1) :
    ν.real (parallelepiped c) * ν'.real (parallelepiped q) = 1 := by
  let e := b.equiv c (Equiv.refl _)
  let D : Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V := LinearMap.toContinuousLinearMap
  let T := D.toLinearMap.comp (e.toLinearMap.dualMap.comp D.symm.toLinearMap)
  have ht : T.det = e.toLinearMap.det := by
    dsimp only [T]
    rw [LinearMap.det_conj,LinearMap.det_dualMap]
  have hb : e.toLinearMap '' parallelepiped b = parallelepiped c := by
    rw [image_parallelepiped]
    congr 1
    funext i
    exact b.equiv_apply i c (Equiv.refl _)
  have hq' : T '' parallelepiped q = parallelepiped p := by
    rw [image_parallelepiped]
    congr 1
    funext i
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro j
    change q i (e (b j)) = p i (b j)
    rw [show e (b j) = c j from b.equiv_apply j c (Equiv.refl _), hp, hq]
  have h1 : ν.real (parallelepiped c) = |e.toLinearMap.det| * ν.real (parallelepiped b) := by
    rw [← hb,measureReal_def, ν.addHaar_image_linearMap,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl
  have h2 : ν'.real (parallelepiped p) = |e.toLinearMap.det| * ν'.real (parallelepiped q) := by
    rw [← hq',measureReal_def, ν'.addHaar_image_linearMap,ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl
  rw [h2] at hu
  rw [h1]
  linarith


theorem exists_dual (ν : Measure V) [ν.IsAddHaarMeasure] :
    ∃ ν' : Measure (StrongDual ℝ V), ν'.IsAddHaarMeasure ∧ DualPair ν ν' := by
  let b := finBasis ℝ V
  let p := star b
  let r := ν.real (parallelepiped b)
  have hr : 0 < r := box_pos ν b
  let η := ENNReal.ofReal r⁻¹ • p.addHaar
  have hη : η.IsAddHaarMeasure :=
    IsAddHaarMeasure.smul _ (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hr)) ENNReal.ofReal_ne_top
  have hn : ν.real (parallelepiped b) * η.real (parallelepiped p) = 1 := by
    change r * (η (parallelepiped p)).toReal = _
    unfold η
    rw [Measure.smul_apply,smul_eq_mul,p.addHaar_self,mul_one,
      ENNReal.toReal_ofReal (inv_pos.mpr hr).le,mul_inv_cancel₀ hr.ne']
  refine ⟨η,hη,?_⟩
  intro κ _ _ d q hq
  let e : Fin (finrank ℝ V) ≃ κ :=
    Fintype.equivOfCardEq ((Fintype.card_fin _).trans (finrank_eq_card_basis d))
  have hp : paired (b.reindex e) (p.reindex e) := by
    intro i j
    rw [Basis.reindex_apply,Basis.reindex_apply]
    simpa only [Equiv.apply_eq_iff_eq,EmbeddingLike.apply_eq_iff_eq] using
      paired_star b (e.symm i) (e.symm j)
  exact invariant _ _ _ _ hp hq (by
    rw [Basis.coe_reindex,Basis.coe_reindex,parallelepiped_comp_equiv,
      parallelepiped_comp_equiv]
    exact hn)

theorem dimension (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : finrank ℝ (StrongDual ℝ V) = finrank ℝ V := by
  rw [finrank_eq_card_basis (star (finBasis ℝ V)),Fintype.card_fin]

omit [BorelSpace V] [ν.IsAddHaarMeasure] [ν'.IsAddHaarMeasure] in
theorem DualPair.segment_value (h : DualPair ν ν') (hd : finrank ℝ V = 1)
    {e : V} {p : StrongDual ℝ V} (he : p e = 1) :
    ν.real (segment ℝ 0 e) * ν'.real (segment ℝ 0 p) = 1 := by
  have hi : Function.Injective (LinearMap.toSpanSingleton ℝ V e) := by
    intro a b hab
    have h' := congrArg p hab
    simpa [he] using h'
  let C := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℝ V e)
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hd,finrank_self])).mp hi⟩
  let b := (Basis.singleton Unit ℝ).map C
  have hb (i : Unit) : b i = e := by
    change C ((Basis.singleton Unit ℝ) i) = e
    rw [Basis.singleton_apply]
    exact (one_smul ℝ e)
  have hp : star b default = p := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    change star b default (b i) = p (b i)
    rw [paired_star, hb,he]
    simp
  have ht := h b (star b) (paired_star b)
  rw [parallelepiped_eq_sum_segment,parallelepiped_eq_sum_segment,
    Fintype.sum_unique,Fintype.sum_unique,hb,hp] at ht
  exact ht

variable {μ : Measure U} [μ.IsAddHaarMeasure]
  {μ' : Measure (StrongDual ℝ U)} [μ'.IsAddHaarMeasure]

omit [DecidableEq ι] [MeasurableSpace U] [BorelSpace U] [FiniteDimensional ℝ U] in
private theorem prod_box (b : Basis ι ℝ U) :
    parallelepiped ((Basis.singleton Unit ℝ).prod b) =
      Icc (0:ℝ) 1 ×ˢ parallelepiped b := by
  rw [← Basis.coe_parallelepiped,Basis.prod_parallelepiped,
    TopologicalSpace.PositiveCompacts.coe_prod,Basis.coe_parallelepiped,
    Basis.coe_parallelepiped]
  congr 1
  rw [parallelepiped_eq_sum_segment,Fintype.sum_unique,Basis.singleton_apply,
    segment_eq_Icc zero_le_one]

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace U] [BorelSpace U] [Fintype ι] in
theorem paired_product (C : V ≃ₗ[ℝ] ℝ × U) (b : Basis ι ℝ U)
    (p : Basis ι ℝ (StrongDual ℝ U)) (hp : paired b p) :
    paired (((Basis.singleton Unit ℝ).prod b).map C.symm)
      (((Basis.singleton Unit ℝ).prod p).map (transpose C)) := by
  intro i j
  rw [Basis.map_apply,Basis.map_apply,transpose_apply,C.apply_symm_apply]
  cases i <;> cases j <;>
    simp [Basis.prod_apply]
  exact hp _ _

omit [DecidableEq ι] in
private theorem chart_box (C : V ≃ₗ[ℝ] ℝ × U) (b : Basis ι ℝ U) :
    ν.real (parallelepiped (((Basis.singleton Unit ℝ).prod b).map C.symm)) =
      Chart.jac μ ν C * μ.real (parallelepiped b) := by
  rw [Basis.coe_map]
  change ν.real (parallelepiped (C.symm.toLinearMap ∘ ((Basis.singleton Unit ℝ).prod b))) = _
  rw [← image_parallelepiped,prod_box]
  have he : C.symm.toLinearMap '' (Icc (0:ℝ) 1 ×ˢ parallelepiped b) =
      C ⁻¹' (Icc (0:ℝ) 1 ×ˢ parallelepiped b) := C.toEquiv.image_symm_eq_preimage _
  rw [he]
  exact Chart.product_chart μ ν C _ b.parallelepiped.isCompact.measurableSet



/-- The product of primal and dual Jacobians is one, with the dual
coordinate map read in the reverse direction. -/
theorem DualPair.reciprocal (h : DualPair ν ν') (hU : DualPair μ μ')
    (C : V ≃ₗ[ℝ] ℝ × U) :
    Chart.jac μ ν C * Chart.jac μ' ν' (transpose C).symm = 1 := by
  let b := finBasis ℝ U
  let p := star b
  have hn := h _ _ (paired_product C b p (paired_star b))
  have hm := hU _ _ (paired_star b)
  have hh := chart_box (ν := ν') (μ := μ') (transpose C).symm p
  rw [LinearEquiv.symm_symm] at hh
  rw [chart_box (μ := μ),hh,mul_mul_mul_comm] at hn
  change μ.real (parallelepiped b) * μ'.real (parallelepiped p) = 1 at hm
  rw [hm,mul_one] at hn
  exact hn

/-- Applied to arbitrary sets, since an invertible linear chart is a
measurable equivalence. This includes lower-dimensional polytopes. -/
theorem DualPair.transpose_volume (h : DualPair ν ν') (hU : DualPair μ μ')
    (C : V ≃ₗ[ℝ] ℝ × U) (K : Set (ℝ × StrongDual ℝ U)) :
    ν'.real (transpose C '' K) = (volume.prod μ').real K / Chart.jac μ ν C := by
  let D := (transpose C).symm
  have hm : MeasurableEmbedding D :=
    D.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have he : transpose C '' K = D ⁻¹' K := (transpose C).toEquiv.image_eq_preimage_symm _
  rw [he,measureReal_def,← hm.map_apply ν',Chart.jac_eq μ' ν' D,Measure.smul_apply,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Chart.jac_pos μ' ν' D).le,
    ← measureReal_def,eq_div_iff (Chart.jac_pos μ ν C).ne']
  rw [mul_comm _ (Chart.jac μ ν C),← mul_assoc,h.reciprocal hU C,one_mul]

#print axioms exists_dual
#print axioms DualPair.segment_value
#print axioms DualPair.reciprocal
#print axioms DualPair.transpose_volume
end Winter.DualSpace


