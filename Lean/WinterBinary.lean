import WinterEquality

/-! The binary effects on a sharp face give an actual H/V presentation in
the dual of the affine value space. No prior H-representation is required. -/
noncomputable section
open scoped Classical
open Set Module WinterBlocks AffineExtension
namespace Winter.Cloud
variable {L : Type*} (A : Cloud L) (F : Finset L)

abbrev Bit := {u : A.Space F // ∀ z ∈ F, A.valAt F z u = 0 ∨ A.valAt F z u = 1}

def fullBit : A.Bit F := ⟨A.unitVec F,fun _ hz => Or.inr (A.at_unit hz)⟩

def flipBit (b : A.Bit F) : A.Bit F :=
  ⟨A.unitVec F - b.val,by
    intro z hz
    rw [map_sub,A.at_unit hz]
    rcases b.property z hz with h|h <;> simp [h]⟩

def bitForm (b : A.Bit F) : StrongDual ℝ (A.Space F) →ₗ[ℝ] ℝ := dualValue b.val

def vertexSet := A.ev F '' (F : Set L)

variable {A F}

theorem eval_hull {z : StrongDual ℝ (A.Space F)}
    (hu : z (A.unitVec F) = 1)
    (hp : ∀ u : A.Space F, (∀ i ∈ F, 0 ≤ A.ev F i u) → 0 ≤ z u) :
    z ∈ convexHull ℝ (A.vertexSet F) := by
  by_contra he
  let _ : LocallyConvexSpace ℝ (StrongDual ℝ (A.Space F)) :=
    NormedSpace.toLocallyConvexSpace (E := StrongDual ℝ (A.Space F))
  have hc := (F.finite_toSet.image (A.ev F)).isCompact_convexHull ℝ
  obtain ⟨f,c,hf,hz⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) hc.isClosed he
  let k : Module.Dual ℝ (Module.Dual ℝ (A.Space F)) :=
    f.toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap
  let w := (Module.evalEquiv ℝ (A.Space F)).symm k
  have hw (y : StrongDual ℝ (A.Space F)) : f y = y w :=
    (Module.apply_evalEquiv_symm_apply ℝ (A.Space F) y.toLinearMap k).symm
  have ha : 0 ≤ z (c • A.unitVec F - w) := by
    apply hp
    intro i hi
    rw [map_sub,map_smul,smul_eq_mul,ev_apply,A.at_unit hi,mul_one]
    exact sub_nonneg.mpr ((hw _).symm.trans_le
      (hf (A.ev F i) (subset_convexHull ℝ _ (mem_image_of_mem _ hi))).le)
  rw [map_sub,map_smul,smul_eq_mul,hu,mul_one] at ha
  rw [hw] at hz
  linarith

theorem bit_presentation (hc : A.model.Cover) (hr : A.Reached F) (hs : 1 < F.card) :
    Presentation (A.vertexSet F) (A.bitForm F) (A.fullBit F) := by
  have hn := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hs)
  refine ⟨F.finite_toSet.image _,(Finset.coe_nonempty.mpr hn).image _,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩ b
    change A.valAt F i b.val ≤ 1
    rcases b.property _ hi with he | he <;> simp [he]
  intro z
  constructor
  · intro hz
    have hh (u : A.Space F) (h : ∀ i ∈ F, 0 ≤ A.valAt F i u) : 0 ≤ z u := by
      have hsub : convexHull ℝ (A.vertexSet F) ⊆ {w | 0 ≤ dualValue u w} := by
        refine convexHull_min ?_ (convex_halfSpace_ge (dualValue u).isLinear _)
        rintro _ ⟨i,hi,rfl⟩
        exact h i hi
      exact hsub hz
    constructor
    · let l := dualValue (A.unitVec F)
      have hsub : convexHull ℝ (A.vertexSet F) ⊆ {w | l w = 1} := by
        refine convexHull_min ?_ (convex_hyperplane l.isLinear _)
        rintro _ ⟨i,hi,rfl⟩
        exact A.at_unit hi
      exact hsub hz
    intro b
    apply hh
    intro i hi
    rcases b.property i hi with h|h <;> simp [h]
  rintro ⟨hu,hb⟩
  refine eval_hull hu (positive_eval hr hs z ?_)
  intro G hg
  obtain ⟨m,hm,ht⟩ := two_levels hc hr hg
  have hh : ∀ i ∈ F, A.valAt F i (m⁻¹ • A.axis F G) = 0 ∨
      A.valAt F i (m⁻¹ • A.axis F G) = 1 := by
    intro i hi
    rw [map_smul,smul_eq_mul,at_axis hg hi]
    by_cases h : i ∈ G
    · simp [(A.sl hg).2.1 i h]
    exact .inr (by rw [ht i hi h,inv_mul_cancel₀ hm.ne'])
  have hp : 0 ≤ z (m⁻¹ • A.axis F G) := hb ⟨_,hh⟩
  rw [map_smul,smul_eq_mul] at hp
  exact nonneg_of_mul_nonneg_right hp (inv_pos.mpr hm)

#print axioms bit_presentation
end Winter.Cloud

namespace Winter.Cloud
variable {L : Type*} (A : Cloud L) (F : Finset L)

/-- A single linear lifting of all restricted values, defined even on points
outside the face. This lifting need not preserve intervals. -/
def prolong : A.Space F →ₗ[ℝ] A.V :=
  ((A.restriction F).rangeRestrict.exists_rightInverse_of_surjective
    (A.restriction F).range_rangeRestrict).choose

theorem prolong_val (u : A.Space F) (i : L) (hi : i ∈ F) :
    (A.prolong F u).val i = A.valAt F i u := by
  have h := ((A.restriction F).rangeRestrict.exists_rightInverse_of_surjective
    (A.restriction F).range_rangeRestrict).choose_spec
  have he : (A.restriction F).rangeRestrict (A.prolong F u) = u := LinearMap.congr_fun h u
  rw [at_mem hi]
  exact congrArg (fun v : A.Space F => v.val ⟨i,hi⟩) he

def probe (x : L) : StrongDual ℝ (A.Space F) :=
  (((LinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) x).comp A.V.subtype).comp
    (A.prolong F)).toContinuousLinearMap

variable {A F} {S : Finset L}

theorem probe_diff (hc : A.model.Cover) (hr : A.Reached S) (h : A.MaxFace F S)
    (x y : Top F S) {u : Func L} (hu : u ∈ A.V) :
    (A.probe F x - A.probe F y) (A.rep F u hu) = u x - u y := by
  let v := A.prolong F (A.rep F u hu)
  have he := agree_top hc hr h (A.V.sub_mem v.property hu) (by
    intro i hi
    change (A.prolong F (A.rep F u hu)).val i - u i = 0
    rw [prolong_val _ _ _ _ hi,at_rep hi,sub_self]) x y
  change v.val x - u x = v.val y - u y at he
  change v.val x - v.val y = _
  linarith

theorem probe_inj (hc : A.model.Cover) (hr : A.Reached S) (h : A.MaxFace F S)
    (x y : Top F S) (he : A.probe F x = A.probe F y) : x = y := by
  by_contra hn
  obtain ⟨u,hu,hu0,hp⟩ := A.exposed x (A.inside hr x.2.1)
  have hh := probe_diff hc hr h x y hu
  rw [_root_.sub_apply,he,sub_self,hu0] at hh
  linarith [hp y (A.inside hr y.2.1) (fun hd => hn (Subtype.ext hd.symm))]

#print axioms probe_inj
end Winter.Cloud
