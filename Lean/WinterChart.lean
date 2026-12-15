import WinterCap
import WinterRecursion
import WinterFrame
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
Two coordinate computations for the Cauchy projection identity.
The normal coefficient is first in a facet chart. The constant coefficient
is first in the ambient chart. All products of measures are explicit.
-/
noncomputable section
open Set Module MeasureTheory Winter.Shadow WinterCap
namespace Winter.Chart

variable {I V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (ν : Measure V)
  (F : Finset I) (a : I → V →ₗ[ℝ] ℝ) (L : I → E →L[ℝ] ℝ)

omit [BorelSpace E] in
private theorem product_real (T : Set E) :
    (volume.prod μ).real (Icc (0:ℝ) 1 ×ˢ T) = μ.real T := by
  rw [measureReal_prod_prod,Real.volume_real_Icc_of_le zero_le_one,sub_zero,one_mul]

section Algebra
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
     [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem facet_preimage (C : V ≃ₗ[ℝ] ℝ × ℝ × E) (r : V →ₗ[ℝ] ℝ)
    (hr : ∀ v, r v = (C v).1)
    (ha : ∀ i ∈ F, ∀ v, a i v = (C v).2.1 + L i (C v).2.2) :
    window F a r = C ⁻¹' (Icc (0:ℝ) 1 ×ˢ effects (F : Set I) L) := by
  ext v
  change (r v ∈ Icc (0:ℝ) 1 ∧ _) ↔ ((C v).1 ∈ Icc (0:ℝ) 1 ∧ _)
  rw [hr]
  exact and_congr_right' ⟨fun h i hi => by rw [← ha i hi]; exact h i hi,
    fun h i hi => by rw [ha i hi]; exact h i hi⟩

theorem facet_window (a : I → (ℝ × ℝ × E) →ₗ[ℝ] ℝ)
    (ha : ∀ i ∈ F, ∀ v, a i v = v.2.1 + L i v.2.2) :
    window F a (LinearMap.fst ℝ ℝ (ℝ × E)) =
      Icc (0:ℝ) 1 ×ˢ effects (F : Set I) L :=
  facet_preimage F a L (LinearEquiv.refl ℝ _) _ (fun _ => rfl) ha

theorem body_preimage (C : V ≃ₗ[ℝ] ℝ × E)
    (ha : ∀ i ∈ F, ∀ v, a i v = (C v).1 + L i (C v).2) :
    body F a = C ⁻¹' effects (F : Set I) L := by
  ext v
  constructor
  · intro h i hi

    rw [← ha i hi]
    exact h i hi
  · intro h i hi
    rw [ha i hi]
    exact h i hi

theorem unit_preimage (C : V ≃ₗ[ℝ] ℝ × E) (r : V →ₗ[ℝ] ℝ) (e : V)
    (hr : ∀ v, r v = (C v).1) (he : C e = (1,0))
    (ha : ∀ i ∈ F, ∀ v, a i v = (C v).1 + L i (C v).2)
    (hne : F.Nonempty) :
    cylinder e r (body F a) = C ⁻¹' (Icc (0:ℝ) 1 ×ˢ widthBall (F : Set I) L) := by
  ext w
  constructor
  · rintro ⟨hw,v,hv,t,rfl⟩
    refine ⟨by rw [← hr]; exact hw,?_⟩
    intro i hi j hj
    have hi' := (hv i hi).2
    have hj' := (hv j hj).1
    rw [ha i hi] at hi'
    rw [ha j hj] at hj'
    simp only [map_add,map_smul,he,Prod.snd_add,Prod.smul_snd,smul_zero,add_zero]
    linarith
  · rintro ⟨hw,hb⟩
    obtain ⟨j,hj,hm⟩ := F.exists_min_image (fun i => L i (C w).2) hne
    let t := (C w).1 + L j (C w).2
    refine ⟨by rw [hr]; exact hw,w - t • e,?_,t,by simp⟩
    intro i hi
    rw [ha i hi]
    simp only [map_sub,map_smul,he,Prod.snd_sub,Prod.smul_snd,smul_zero,sub_zero,
      Prod.fst_sub,Prod.smul_fst,smul_eq_mul,mul_one,t]
    constructor <;> linarith [hm i hi,hb i hi j hj]

theorem unit_cylinder (a : I → (ℝ × E) →ₗ[ℝ] ℝ)
    (ha : ∀ i ∈ F, ∀ v, a i v = v.1 + L i v.2) (hne : F.Nonempty) :
    cylinder (1,0) (LinearMap.fst ℝ ℝ E) (body F a) =
      Icc (0:ℝ) 1 ×ˢ widthBall (F : Set I) L :=
  unit_preimage F a L (LinearEquiv.refl ℝ _) _ (1,0) (fun _ => rfl) rfl ha hne

end Algebra

theorem facet_measure (a : I → (ℝ × ℝ × E) →ₗ[ℝ] ℝ)
    (ha : ∀ i ∈ F, ∀ v, a i v = v.2.1 + L i v.2.2)
    (hne : F.Nonempty) (hs : Separates (F : Set I) L) :
    (volume.prod (volume.prod μ)).real (window F a (LinearMap.fst ℝ ℝ (ℝ × E))) =
      μ.real (widthBall (F : Set I) L) / (↑(finrank ℝ E)+1) := by
  rw [facet_window F L a ha,product_real]
  exact effects_volume μ F.finite_toSet hne hs

omit [BorelSpace E] in
theorem unit_measure (a : I → (ℝ × E) →ₗ[ℝ] ℝ)
    (ha : ∀ i ∈ F, ∀ v, a i v = v.1 + L i v.2) (hne : F.Nonempty) :
    (volume.prod μ).real (cylinder (1,0) (LinearMap.fst ℝ ℝ E) (body F a)) =
      μ.real (widthBall (F : Set I) L) := by
  rw [unit_cylinder F L a ha hne,product_real]


omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace E] [BorelSpace E] in
theorem facet_compact (C : V ≃ₗ[ℝ] ℝ × ℝ × E) (r : V →ₗ[ℝ] ℝ)
    (hr : ∀ v, r v = (C v).1)
    (ha : ∀ i ∈ F, ∀ v, a i v = (C v).2.1 + L i (C v).2.2)
    (hne : F.Nonempty) (hs : Separates (F : Set I) L) :
    IsCompact (window F a r) := by
  rw [facet_preimage F a L C r hr ha]
  exact (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr C.injective : LinearMap.ker C.toLinearMap = ⊥)).isCompact_preimage
    (isCompact_Icc.prod (compact_effects hne hs))

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace E] [BorelSpace E] in
theorem body_compact (C : V ≃ₗ[ℝ] ℝ × E)
    (ha : ∀ i ∈ F, ∀ v, a i v = (C v).1 + L i (C v).2)
    (hne : F.Nonempty) (hs : Separates (F : Set I) L) :
    IsCompact (body F a) := by
  rw [body_preimage F a L C ha]
  exact (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr C.injective : LinearMap.ker C.toLinearMap = ⊥)).isCompact_preimage
    (compact_effects hne hs)

theorem facet_chart (C : V ≃ₗ[ℝ] ℝ × ℝ × E) (r : V →ₗ[ℝ] ℝ)
    (hr : ∀ v, r v = (C v).1)
    (ha : ∀ i ∈ F, ∀ v, a i v = (C v).2.1 + L i (C v).2.2)
    (hne : F.Nonempty) (hs : Separates (F : Set I) L)
    {k : ℝ} (hk : 0 ≤ k)
    (hm : ν.map C = ENNReal.ofReal k • (volume.prod (volume.prod μ))) :
    ν.real (window F a r) =
      k * (μ.real (widthBall (F : Set I) L) / (↑(finrank ℝ E)+1)) := by
  have hmeas : Measurable C := C.toLinearMap.continuous_of_finiteDimensional.measurable
  have hset := (measurableSet_Icc (a := (0:ℝ)) (b := 1)).prod (effects_closed (S := (F : Set I)) (L := L)).measurableSet
  rw [facet_preimage F a L C r hr ha,measureReal_def,
      ← Measure.map_apply hmeas hset,hm,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hk,← measureReal_def,product_real]
  exact congrArg (k * ·) (effects_volume μ F.finite_toSet hne hs)

theorem unit_chart (C : V ≃ₗ[ℝ] ℝ × E) (r : V →ₗ[ℝ] ℝ) (e : V)
    (hr : ∀ v, r v = (C v).1) (he : C e = (1,0))
    (ha : ∀ i ∈ F, ∀ v, a i v = (C v).1 + L i (C v).2)
    (hne : F.Nonempty) (hs : Separates (F : Set I) L)
    {k : ℝ} (hk : 0 ≤ k)
    (hm : ν.map C = ENNReal.ofReal k • (volume.prod μ)) :
    ν.real (cylinder e r (body F a)) = k * μ.real (widthBall (F : Set I) L) := by
  have hmeas : Measurable C := C.toLinearMap.continuous_of_finiteDimensional.measurable
  have hset := (measurableSet_Icc (a := (0:ℝ)) (b := 1)).prod (compact_widthBall hs).measurableSet
  rw [unit_preimage F a L C r e hr he ha hne,measureReal_def,
      ← Measure.map_apply hmeas hset,hm,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hk,← measureReal_def,product_real]



open MeasureTheory.Measure
variable [ν.IsAddHaarMeasure]

/-- Conversion from a Haar measure on the full space to height times a
chosen quotient Haar measure. Both measures may be independently scaled. -/
def jac (C : V ≃ₗ[ℝ] ℝ × E) : ℝ :=
  let _ : (ν.map C).IsAddHaarMeasure := C.toContinuousLinearEquiv.isAddHaarMeasure_map ν
  (addHaarScalarFactor (ν.map C) (volume.prod μ) : ℝ)

theorem jac_pos (C : V ≃ₗ[ℝ] ℝ × E) : 0 < jac μ ν C := by
  let _ : (ν.map C).IsAddHaarMeasure := C.toContinuousLinearEquiv.isAddHaarMeasure_map ν
  exact addHaarScalarFactor_pos_of_isAddHaarMeasure (ν.map C) (volume.prod μ)

theorem jac_eq (C : V ≃ₗ[ℝ] ℝ × E) :
    ν.map C = ENNReal.ofReal (jac μ ν C) • (volume.prod μ) := by
  let _ : (ν.map C).IsAddHaarMeasure := C.toContinuousLinearEquiv.isAddHaarMeasure_map ν
  rw [jac, ENNReal.ofReal_coe_nnreal]
  exact isAddLeftInvariant_eq_smul _ _

theorem product_chart (C : V ≃ₗ[ℝ] ℝ × E) (T : Set E) (hT : MeasurableSet T) :
    ν.real (C ⁻¹' (Icc (0:ℝ) 1 ×ˢ T)) = jac μ ν C * μ.real T := by
  have hmeas : Measurable C := C.toLinearMap.continuous_of_finiteDimensional.measurable
  rw [measureReal_def, ← Measure.map_apply hmeas (measurableSet_Icc.prod hT),
    jac_eq μ ν C, Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (jac_pos μ ν C).le,← measureReal_def,product_real]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
def split {r : V →ₗ[ℝ] ℝ} {e : V} (h : r e = 1) : V ≃ₗ[ℝ] ℝ × LinearMap.ker r :=
  let u := LinearMap.id - r.smulRight e
  let f := u.codRestrict (LinearMap.ker r) (by
    intro v
    change r (v - r v • e) = 0
    simp [h])
  LinearEquiv.ofBijective (r.prod f) (by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      have hr : r v = 0 := congrArg Prod.fst hv
      have hf : v - r v • e = 0 := congrArg Subtype.val (congrArg Prod.snd hv)
      simpa [hr] using hf
    · rintro ⟨t,v⟩
      refine ⟨v.val + t • e, ?_⟩
      have hr : r (v.val + t • e) = t := by
        simp [h,LinearMap.mem_ker.mp v.property]
      refine Prod.ext hr (Subtype.ext ?_)
      change v.val + t • e - r (v.val + t • e) • e = v.val
      rw [hr,add_sub_cancel_right])

omit [MeasurableSpace V] [BorelSpace V] in
theorem split_dim {r : V →ₗ[ℝ] ℝ} {e : V} (h : r e = 1) :
    finrank ℝ V = finrank ℝ (LinearMap.ker r) + 1 := by
  rw [(split h).finrank_eq,finrank_prod,finrank_self,add_comm]

end Winter.Chart

namespace Winter.Cloud
open Chart
variable {I : Type*} (A : Cloud I) (S : Finset I)

set_option backward.isDefEq.respectTransparency false in
def transverse (r : A.Space S →ₗ[ℝ] ℝ) (i : I) :
    LinearMap.ker r →L[ℝ] ℝ :=
  ⟨(A.valAt S i).domRestrict (LinearMap.ker r),
   (A.valAt S i).continuous_of_finiteDimensional.comp continuous_subtype_val⟩

set_option backward.isDefEq.respectTransparency false in
theorem transverse_sep {r : A.Space S →ₗ[ℝ] ℝ} (hne : S.Nonempty)
    (hr : r (A.unitVec S) = 1) :
    Separates (E := ↥(LinearMap.ker r)) (S : Set I) (A.transverse S r) := by
  intro u hu
  obtain ⟨i,hi⟩ := hne
  let c := A.valAt S i u.val
  have he : u.val = c • A.unitVec S := by
    apply Subtype.ext
    funext j
    rw [← at_mem j.property,← at_mem j.property,map_smul,at_unit _ j.property,smul_eq_mul,mul_one]
    exact hu j j.property i hi
  have h0 := LinearMap.mem_ker.mp u.property
  rw [he,map_smul,hr,smul_eq_mul,mul_one] at h0
  exact Subtype.ext (he.trans (by rw [h0,zero_smul]; rfl))

set_option backward.isDefEq.respectTransparency false in
theorem cylinder_value (μ : Measure (A.Space S)) [μ.IsAddHaarMeasure]
    {r : A.Space S →ₗ[ℝ] ℝ} (hne : S.Nonempty) (hr : r (A.unitVec S) = 1) :
    μ.real (cylinder (A.unitVec S) r (body S (A.valAt S))) =
      (finrank ℝ (A.Space S) : ℝ) * μ.real (body S (A.valAt S)) := by
  let C := Chart.split hr
  let η : Measure (LinearMap.ker r) := Measure.addHaar
  let L := A.transverse S r
  have ha (i : I) (hi : i ∈ S) (v : A.Space S) :
      A.valAt S i v = (C v).1 + L i (C v).2 := by
    change A.valAt S i v = r v + A.valAt S i (v-r v • A.unitVec S)
    simp [at_unit _ hi]
  have he : C (A.unitVec S) = (1,0) := by
    refine Prod.ext hr (Subtype.ext ?_)
    change A.unitVec S - r (A.unitVec S) • A.unitVec S = 0
    rw [hr,one_smul,sub_self]
  have hs := A.transverse_sep S hne hr
  have hm : Measurable C := C.toLinearMap.continuous_of_finiteDimensional.measurable
  rw [unit_chart η μ S _ L C r _ (fun _ => rfl) he ha hne hs
      (jac_pos η μ C).le (jac_eq η μ C),body_preimage S _ L C ha,
      measureReal_def μ,← Measure.map_apply hm effects_closed.measurableSet,
      jac_eq η μ C,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (jac_pos η μ C).le,← measureReal_def,
      effects_volume η S.finite_toSet hne hs,split_dim hr,Nat.cast_add,Nat.cast_one]
  field_simp
  rfl



variable {A S} {F : Finset I}

/-- Restriction to a facet, as an actual map of finite value spaces. -/
def restrictFace (A : Cloud I) (h : F ⊆ S) : A.Space S →ₗ[ℝ] A.Space F :=
  let D := LinearMap.pi (fun i : F => A.valAt S i)
  D.codRestrict (A.Space F) (by
    intro v
    obtain ⟨u,hu,rfl⟩ := has_rep v
    refine ⟨⟨u,hu⟩,?_⟩
    funext i
    exact (at_rep (h i.property) hu).symm)

theorem at_restrict (h : F ⊆ S) {i : I} (hi : i ∈ F) (v : A.Space S) :
    A.valAt F i (A.restrictFace h v) = A.valAt S i v := by
  rw [at_mem hi]
  rfl

theorem restrict_surj (A : Cloud I) (h : F ⊆ S) :
    Function.Surjective (A.restrictFace h) := by
  intro v
  obtain ⟨u,hu,rfl⟩ := has_rep v
  refine ⟨A.rep S u hu,Subtype.ext ?_⟩
  funext i
  exact at_rep (h i.property) hu

theorem restrict_axis (h : A.MaxFace F S) :
    A.restrictFace h.1.1 (A.axis S F) = 0 := by
  apply Subtype.ext
  funext i
  exact (at_axis h (h.1.1 i.property)).trans ((A.sl h).2.1 i i.property)

/-- Splitting along the actual positive slack of the facet. -/
def facetCoord (h : A.MaxFace F S) {r : A.Space S →ₗ[ℝ] ℝ}
    (hr : r (A.axis S F) = 1) : A.Space S ≃ₗ[ℝ] ℝ × A.Space F :=
  LinearEquiv.ofBijective (r.prod (A.restrictFace h.1.1)) (by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro u hu
      have hru : r u = 0 := congrArg Prod.fst hu
      have hv : A.restrictFace h.1.1 u = 0 := congrArg Prod.snd hu
      obtain ⟨c,hc⟩ := kernel_line h (u := u) (by
        intro i hi
        rw [← at_restrict h.1.1 hi,hv,map_zero])
      rw [← axis_eq h] at hc
      rw [hc,map_smul,hr,smul_eq_mul,mul_one] at hru
      rw [hc,hru,zero_smul]
    · rintro ⟨t,v⟩
      obtain ⟨u,hu⟩ := A.restrict_surj h.1.1 v
      refine ⟨u + (t - r u) • A.axis S F,Prod.ext ?_ ?_⟩
      · change r (u+(t-r u) • A.axis S F) = t
        simp [hr]
      · change A.restrictFace h.1.1 (u+(t-r u) • A.axis S F) = v
        rw [map_add,map_smul,restrict_axis h,smul_zero,add_zero,hu])

theorem facet_dim (h : A.MaxFace F S) :
    finrank ℝ (A.Space S) = finrank ℝ (A.Space F)+1 := by
  obtain ⟨r,hr⟩ := A.coordinates S
  rw [(facetCoord h (hr F (mem_facets.mpr h))).finrank_eq,finrank_prod,finrank_self,add_comm]

variable {r : A.Space S →ₗ[ℝ] ℝ}

def factor (h : A.MaxFace F S) (hr : r (A.axis S F) = 1)
    (μ : Measure (A.Space S)) [μ.IsAddHaarMeasure]
    (ν : Measure (A.Space F)) [ν.IsAddHaarMeasure] : ℝ :=
  jac ν μ (facetCoord h hr)

theorem factor_pos (h : A.MaxFace F S) (hr : r (A.axis S F) = 1)
    (μ : Measure (A.Space S)) [μ.IsAddHaarMeasure]
    (ν : Measure (A.Space F)) [ν.IsAddHaarMeasure] : 0 < factor h hr μ ν :=
  jac_pos ν μ (facetCoord h hr)

theorem window_value (h : A.MaxFace F S) (hr : r (A.axis S F) = 1)
    (μ : Measure (A.Space S)) [μ.IsAddHaarMeasure]
    (ν : Measure (A.Space F)) [ν.IsAddHaarMeasure] :
    μ.real (window F (A.valAt S) r) = factor h hr μ ν * ν.real (body F (A.valAt F)) := by
  have he : window F (A.valAt S) r =
      facetCoord h hr ⁻¹' (Icc (0:ℝ) 1 ×ˢ body F (A.valAt F)) := by
    ext v
    change (_ ∧ _) ↔ (r v ∈ Icc (0:ℝ) 1 ∧ A.restrictFace h.1.1 v ∈ body F (A.valAt F))
    apply and_congr_right'
    constructor
    · intro hv i hi
      rw [at_restrict h.1.1 hi]
      exact hv i hi
    · intro hv i hi
      rw [← at_restrict h.1.1 hi]
      exact hv i hi
  rw [he]
  exact product_chart ν μ (facetCoord h hr) _ (A.compact_body F).measurableSet




/-- The actual restriction image, with the normal coefficient eliminated. -/
theorem cylinder_restriction (h : A.MaxFace F S) (hr : r (A.axis S F) = 1)
    (μ : Measure (A.Space S)) [μ.IsAddHaarMeasure]
    (ν : Measure (A.Space F)) [ν.IsAddHaarMeasure] :
    μ.real (cylinder (A.axis S F) r (body S (A.valAt S))) =
      factor h hr μ ν * ν.real (A.restrictFace h.1.1 '' body S (A.valAt S)) := by
  have he : cylinder (A.axis S F) r (body S (A.valAt S)) =
      facetCoord h hr ⁻¹' (Icc (0:ℝ) 1 ×ˢ (A.restrictFace h.1.1 '' body S (A.valAt S))) := by
    ext v
    change (_ ∧ _) ↔ (r v ∈ Icc (0:ℝ) 1 ∧ A.restrictFace h.1.1 v ∈ _)
    apply and_congr_right'
    constructor
    · rintro ⟨x,hx,t,rfl⟩
      exact ⟨x,hx,by rw [map_add,map_smul,restrict_axis h,smul_zero,add_zero]⟩
    · rintro ⟨x,hx,hv⟩
      have heq : A.restrictFace h.1.1 (v-x) = 0 := by rw [map_sub,hv,sub_self]
      obtain ⟨t,ht⟩ := kernel_line h (u := v-x) (by
        intro i hi
        rw [← at_restrict h.1.1 hi,heq,map_zero])
      rw [← axis_eq h] at ht
      exact ⟨x,hx,t,by rw [← ht,add_sub_cancel]⟩
  rw [he]
  exact product_chart ν μ (facetCoord h hr) _
    ((A.compact_body S).image (A.restrictFace h.1.1).continuous_of_finiteDimensional).measurableSet

theorem width_recursion (hr : A.Reached S) (hne : S.Nonempty)
    (μ : Measure (A.Space S)) [μ.IsAddHaarMeasure]
    (ν : ∀ F, Measure (A.Space F)) [∀ F, (ν F).IsAddHaarMeasure]
    (r₀ : A.Space S →ₗ[ℝ] ℝ) (hr₀ : r₀ (A.unitVec S) = 1)
    (R : Finset I → A.Space S →ₗ[ℝ] ℝ)
    (hR : ∀ F ∈ A.facets S, R F (A.axis S F) = 1)
    (c : Finset I → ℝ) (b : ℝ) (hc : ∀ F ∈ A.facets S, 0 < c F)
    (hs : ∀ i ∈ S, ∑ F ∈ A.facets S, c F * A.slack F S i = b) :
    let m := b * ((finrank ℝ (A.Space S) : ℝ) * μ.real (body S (A.valAt S)))
    let n := ∑ F ∈ (A.facets S).attach, c F *
      (factor (mem_facets.mp F.property) (hR F F.property) μ (ν F) *
         (ν F).real (body F (A.valAt F)))
    m ≤ n ∧ (m = n ↔ ∀ F ∈ A.facets S, A.CanLift F S) := by
  have hv := volume_step hr hne μ r₀ hr₀ R hR c b hc hs
  dsimp only at hv ⊢
  rw [cylinder_value A S μ hne hr₀,← Finset.sum_attach] at hv
  have he : (∑ F ∈ (A.facets S).attach, c F * μ.real (window F (A.valAt S) (R F))) =
      ∑ F ∈ (A.facets S).attach, c F *
        (factor (mem_facets.mp F.property) (hR F F.property) μ (ν F) *
         (ν F).real (body F (A.valAt F))) :=
    Finset.sum_congr rfl fun F _ =>
      congrArg (c F * ·) (window_value (mem_facets.mp F.property) (hR F F.property) μ (ν F))
  rw [he] at hv
  exact hv

#print axioms Winter.Chart.unit_measure
#print axioms Winter.Chart.facet_measure
#print axioms cylinder_value
#print axioms facet_dim
#print axioms factor_pos
#print axioms window_value
#print axioms cylinder_restriction
#print axioms width_recursion
end Winter.Cloud

