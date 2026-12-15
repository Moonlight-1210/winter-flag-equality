import Mathlib.Analysis.LocallyConvex.WithSeminorms
import WinterFrame
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
Decomposition of the truncated cone of evaluations into the pyramids
over all facets missing a prescribed vertex. This is an equality of sets,
before discarding any boundaries of measure zero.
-/

noncomputable section
open scoped Classical
open Set AffineExtension
namespace Winter.Cloud
variable {L : Type*}

def ev (A : Cloud L) (S : Finset L) (i : L) : StrongDual ℝ (A.Space S) :=
  (A.valAt S i).toContinuousLinearMap

def evalCone (A : Cloud L) (S F : Finset L) : Set (StrongDual ℝ (A.Space S)) :=
  convexHull ℝ (insert 0 (A.ev S '' (F : Set L)))

def pyramid (A : Cloud L) (S : Finset L) (x : L) (F : Finset L) :
    Set (StrongDual ℝ (A.Space S)) :=
  {z | ∃ t ∈ Icc (0:ℝ) 1, ∃ y ∈ A.evalCone S F,
    z = (1-t) • A.ev S x + t • y}

variable {A : Cloud L} {S F : Finset L} {x : L}

theorem ev_apply (A : Cloud L) (S : Finset L) (x : L) (v : A.Space S) :
    A.ev S x v = A.valAt S x v := rfl

theorem evalCone_zero (A : Cloud L) (S F : Finset L) : 0 ∈ A.evalCone S F :=
  subset_convexHull ℝ _ (mem_insert _ _)

theorem ev_mem (A : Cloud L) (S : Finset L) (hx : x ∈ F) : A.ev S x ∈ A.evalCone S F :=
  subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_image_of_mem _ hx))

theorem evalCone_convex (A : Cloud L) (S F : Finset L) :
    Convex ℝ (A.evalCone S F) := convex_convexHull ℝ _

set_option maxHeartbeats 700000 in
theorem evalCone_compact (A : Cloud L) (S F : Finset L) :
    IsCompact (A.evalCone S F) := ((F.finite_toSet.image (A.ev S)).insert 0).isCompact_convexHull ℝ

theorem evalCone_mono (A : Cloud L) (S : Finset L) {F G : Finset L} (h : F ⊆ G) :
    A.evalCone S F ⊆ A.evalCone S G :=
  convexHull_mono (insert_subset_insert (image_mono (Finset.coe_subset.mpr h)))

theorem pyramid_subset (h : A.MaxFace F S) (hx : x ∈ S) :
    A.pyramid S x F ⊆ A.evalCone S S := by
  rintro _ ⟨t,ht,y,hy,rfl⟩
  exact (A.evalCone_convex S S) (A.ev_mem S hx) (A.evalCone_mono S h.1.1 hy)
    (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem evalCone_nonneg {z : StrongDual ℝ (A.Space S)} (hz : z ∈ A.evalCone S F)
    {u : A.Space S} (hu : ∀ i ∈ F, 0 ≤ A.ev S i u) : 0 ≤ z u := by
  let l := (ContinuousLinearMap.apply ℝ ℝ u).toLinearMap
  have he : A.evalCone S F ⊆ {w | 0 ≤ l w} := by
    apply convexHull_min _ (convex_halfSpace_ge l.isLinear 0)
    rintro _ (rfl|⟨i,hi,rfl⟩)
    · change 0 ≤ l 0; rw [map_zero]
    · exact hu i hi
  exact he hz

theorem evalCone_mass {z : StrongDual ℝ (A.Space S)} (hz : z ∈ A.evalCone S S) :
    z (A.unitVec S) ≤ 1 := by
  let l := (ContinuousLinearMap.apply ℝ ℝ (A.unitVec S)).toLinearMap
  have he : A.evalCone S S ⊆ {w | l w ≤ 1} := by
    apply convexHull_min _ (convex_halfSpace_le l.isLinear 1)
    rintro _ (rfl|⟨i,hi,rfl⟩)
    · change l 0 ≤ 1; rw [map_zero]; exact zero_le_one
    · exact (A.at_unit hi).le
  exact he hz

private theorem dual_point {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : StrongDual ℝ (StrongDual ℝ V)) :
    ∃ w : V, ∀ z : StrongDual ℝ V, f z = z w := by
  let k : Module.Dual ℝ (Module.Dual ℝ V) :=
    f.toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap
  refine ⟨(Module.evalEquiv ℝ V).symm k,fun z => ?_⟩
  exact (Module.apply_evalEquiv_symm_apply ℝ V z.toLinearMap k).symm

/-- Separation, in a form that also handles the zero dilation. -/
theorem evalCone_scaled (hf : F ⊆ S) {z : StrongDual ℝ (A.Space S)}
    {t : ℝ} (hm : z (A.unitVec S) ≤ t)
    (hp : ∀ u : A.Space S, (∀ i ∈ F, 0 ≤ A.ev S i u) → 0 ≤ z u) :
    ∃ y ∈ A.evalCone S F, z = t • y := by
  let D := A.evalCone S F
  let l : StrongDual ℝ (A.Space S) →ₗ[ℝ] StrongDual ℝ (A.Space S) := t • LinearMap.id
  have hc := (A.evalCone_convex S F).linear_image l
  have hl : Continuous l := continuous_const.smul continuous_id
  have hk := (A.evalCone_compact S F).image hl
  suffices z ∈ l '' D by
    obtain ⟨y,hy,he⟩ := this
    exact ⟨y,hy,he.symm⟩
  by_contra hn
  let _ : LocallyConvexSpace ℝ (StrongDual ℝ (A.Space S)) :=
    NormedSpace.toLocallyConvexSpace (E := StrongDual ℝ (A.Space S))
  obtain ⟨f,c,hf',hgt⟩ := geometric_hahn_banach_closed_point hc hk.isClosed hn
  obtain ⟨w,hw⟩ := dual_point f
  rw [hw] at hgt
  let B : Finset ℝ := insert 0 (F.image (fun i => A.ev S i w))
  obtain ⟨b,hb,hmax⟩ := B.exists_max_image id ⟨0,by simp [B]⟩
  have hb0 : 0 ≤ b := hmax 0 (by simp [B])
  have hu : ∀ i ∈ F, 0 ≤ A.ev S i (b • A.unitVec S - w) := by
    intro i hi
    rw [map_sub,map_smul,smul_eq_mul,ev_apply,A.at_unit (hf hi),mul_one]
    exact sub_nonneg.mpr (hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)))
  have hlt : b*t < c := by
    rw [mul_comm]
    rcases Finset.mem_insert.mp hb with he|he
    · rw [he,mul_zero]
      simpa using hf' 0 ⟨0,A.evalCone_zero S F,map_zero _⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have he := hf' _ (mem_image_of_mem l (A.ev_mem S hi))
    rw [hw] at he
    exact he
  have hpos := hp _ hu
  rw [map_sub,map_smul,smul_eq_mul] at hpos
  linarith [mul_le_mul_of_nonneg_left hm hb0]


theorem facet_exists (hr : A.Reached S) (hs : 1 < S.card) :
    ∃ F, A.MaxFace F S := by
  obtain ⟨i,hi,j,hj,hn⟩ := Finset.one_lt_card.mp hs
  obtain ⟨u,hu,hz,hp⟩ := A.exposed i (A.inside hr hi)
  have he : A.Ex {i} S := by
    refine ⟨Finset.singleton_subset_iff.mpr hi,Finset.singleton_nonempty _,u,hu,?_,?_⟩
    · simpa using hz
    · exact fun y hy hny => hp y (A.inside hr hy) (by simpa using hny)
  obtain ⟨F,hF,_⟩ := A.over he ⟨he.1,fun h => hn (Finset.mem_singleton.mp (h hj)).symm⟩
  exact ⟨F,hF⟩

/-- An affine function positive somewhere on a face and nonnegative
everywhere there vanishes only on a subset of a proper facet. -/
private theorem zero_facet (hr : A.Reached S) (hs : 1 < S.card)
    {u : Func L} (hu : u ∈ A.V) (hp : ∀ i ∈ S, 0 ≤ u i) (hn : ¬∀ i ∈ S, u i = 0) :
    ∃ F, A.MaxFace F S ∧ ∀ i ∈ S, u i = 0 → i ∈ F := by
  by_cases h : ∃ i ∈ S, u i = 0
  · obtain ⟨i,hi,hz⟩ := h
    have he := A.zeros hu hp hi hz
    obtain ⟨F,hF,hsub⟩ := A.over he ⟨he.1,fun h' =>
      hn (fun _ hi' => (Finset.mem_filter.mp (h' hi')).2)⟩
    exact ⟨F,hF,fun _ hj he' => hsub (Finset.mem_filter.mpr ⟨hj,he'⟩)⟩
  obtain ⟨F,hF⟩ := facet_exists hr hs
  exact ⟨F,hF,fun i hi he => (h ⟨i,hi,he⟩).elim⟩

/-- The positive cone in the value space is generated by the facet slacks,
in the dual testing formulation. -/
private theorem positive_eval_rep (hr : A.Reached S) (hs : 1 < S.card)
    (z : StrongDual ℝ (A.Space S)) (hz : ∀ F, A.MaxFace F S → 0 ≤ z (A.axis S F))
    (u : Func L) (hu : u ∈ A.V) (hp : ∀ i ∈ S, 0 ≤ u i) :
    0 ≤ z (A.rep S u hu) := by
  by_cases hn : ∀ i ∈ S, u i = 0
  · have he : A.rep S u hu = 0 := Subtype.ext (funext fun i => hn i i.property)
    rw [he,map_zero]
  obtain ⟨F,hf,hzero⟩ := zero_facet hr hs hu hp hn
  obtain ⟨c,hc,j,hj,hjn,hj0⟩ := A.reduce hf u
  let v := u - c • A.slack F S
  have hv := A.V.sub_mem hu (A.V.smul_mem c (A.sl hf).1)
  have hcv : 0 ≤ c := by
    by_contra! hn'
    linarith [mul_neg_of_neg_of_pos hn' ((A.sl hf).2.2 j hj hjn),hp j hj]
  have he (i : L) (hi : i ∈ F) : v i = u i := by simp [v,(A.sl hf).2.1 _ hi]
  have hvp : ∀ i ∈ S, 0 ≤ v i := by
    intro i hi
    by_cases hi' : i ∈ F
    · rw [he i hi']; exact hp i hi
    exact hc i hi hi'
  have hsmall : S.filter (fun i => v i ≠ 0) ⊂ S.filter (fun i => u i ≠ 0) := by
    constructor
    · intro i hi
      obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi,fun h => hi' ((he i (hzero i hi h)).trans h)⟩
    · intro h
      exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr
        ⟨hj,fun h' => hjn (hzero j hj h')⟩))).2 hj0
  have hrec := positive_eval_rep hr hs z hz v hv hvp
  have heq : A.rep S v hv = A.rep S u hu - c • A.axis S F := by
    rw [axis_eq hf]
    rfl
  rw [heq,map_sub,map_smul,smul_eq_mul] at hrec
  exact (mul_nonneg hcv (hz F hf)).trans (sub_nonneg.mp hrec)
termination_by (S.filter fun i => u i ≠ 0).card
decreasing_by exact Finset.card_lt_card hsmall

theorem positive_eval (hr : A.Reached S) (hs : 1 < S.card)
    (z : StrongDual ℝ (A.Space S)) (hz : ∀ F, A.MaxFace F S → 0 ≤ z (A.axis S F))
    (u : A.Space S) (hp : ∀ i ∈ S, 0 ≤ A.ev S i u) : 0 ≤ z u := by
  obtain ⟨v,hv,rfl⟩ := has_rep u
  exact positive_eval_rep hr hs z hz v hv (fun i hi => by
    simpa only [ev_apply,at_rep hi] using hp i hi)


theorem axis_nonneg (h : A.MaxFace F S) {i : L} (hi : i ∈ S) :
    0 ≤ A.ev S i (A.axis S F) := by
  rw [ev_apply,at_axis h hi]
  by_cases he : i ∈ F
  · exact ((A.sl h).2.1 _ he).ge
  exact ((A.sl h).2.2 _ hi he).le

theorem axis_pos_off (h : A.MaxFace F S) (hx : x ∈ S) (hn : x ∉ F) :
    0 < A.ev S x (A.axis S F) := by
  rw [ev_apply,at_axis h hx]
  exact (A.sl h).2.2 x hx hn

theorem axis_zero_on (h : A.MaxFace F S) (hx : x ∈ F) :
    A.ev S x (A.axis S F) = 0 := by
  rw [ev_apply,at_axis h (h.1.1 hx)]
  exact (A.sl h).2.1 x hx

/-- Positivity on all facet slack directions is a complete description. -/
theorem evalCone_iff (hr : A.Reached S) (hs : 1 < S.card)
    {z : StrongDual ℝ (A.Space S)} :
    z ∈ A.evalCone S S ↔ z (A.unitVec S) ≤ 1 ∧
      ∀ F, A.MaxFace F S → 0 ≤ z (A.axis S F) := by
  refine ⟨fun h => ⟨evalCone_mass h,fun _ hf =>
    evalCone_nonneg h (fun _ hi => axis_nonneg hf hi)⟩,?_⟩
  rintro ⟨hm,hp⟩
  obtain ⟨y,hy,he⟩ := evalCone_scaled (Finset.Subset.refl S) hm (positive_eval hr hs z hp)
  rwa [he,one_smul]

theorem missing_nonempty (hr : A.Reached S) (hs : 1 < S.card) (hx : x ∈ S) :
    ((A.facets S).filter (fun F => x ∉ F)).Nonempty := by
  by_contra h
  have h0 (F) (hf : A.MaxFace F S) : 0 ≤ (-A.ev S x) (A.axis S F) := by
    have he : x ∈ F := by
      by_contra hn
      exact h ⟨F,Finset.mem_filter.mpr ⟨mem_facets.mpr hf,hn⟩⟩
    rw [neg_apply,axis_zero_on hf he,neg_zero]
  have hp := positive_eval hr hs _ h0 (A.unitVec S)
    (fun i hi => by rw [ev_apply,A.at_unit hi]; exact zero_le_one)
  rw [neg_apply,ev_apply,A.at_unit hx] at hp
  norm_num at hp

/-- A positive functional annihilating the slack of a facet is already
positive on functions known to be nonnegative just on that facet. -/
theorem positive_on_facet (h : A.MaxFace F S) {z : StrongDual ℝ (A.Space S)}
    (hp : ∀ u : A.Space S, (∀ i ∈ S, 0 ≤ A.ev S i u) → 0 ≤ z u)
    (hz : z (A.axis S F) = 0)
    (u : A.Space S) (hu : ∀ i ∈ F, 0 ≤ A.ev S i u) : 0 ≤ z u := by
  let a (i : L) := -A.ev S i u / A.ev S i (A.axis S F)
  obtain ⟨j,_,hj⟩ := (S \ F).exists_max_image a (Finset.sdiff_nonempty.mpr h.2.1.2)
  have he : ∀ i ∈ S, 0 ≤ A.ev S i (u + a j • A.axis S F) := by
    intro i hi
    rw [map_add,map_smul,smul_eq_mul]
    by_cases hi' : i ∈ F
    · rw [axis_zero_on h hi',mul_zero,add_zero]
      exact hu i hi'
    have hh : -A.ev S i u ≤ a j * A.ev S i (A.axis S F) :=
      (div_le_iff₀ (axis_pos_off h hi hi')).mp (hj i (Finset.mem_sdiff.mpr ⟨hi,hi'⟩))
    linarith
  simpa only [map_add,map_smul,hz,smul_zero,add_zero] using hp _ he

/-- The minimizing ratio gives the first facet met by the ray from x.
All denominators are strictly positive, including at nonsimple vertices. -/
theorem pyramid_hit (hr : A.Reached S) (hs : 1 < S.card) (hx : x ∈ S)
    {z : StrongDual ℝ (A.Space S)} (hz : z ∈ A.evalCone S S) :
    ∃ F ∈ (A.facets S).filter (fun F => x ∉ F), z ∈ A.pyramid S x F := by
  let e := A.ev S x
  let r (F : Finset L) := z (A.axis S F) / e (A.axis S F)
  obtain ⟨F,hF,hmin⟩ := Finset.exists_min_image _ r (missing_nonempty hr hs hx)
  refine ⟨F,hF,?_⟩
  obtain ⟨hF,hxf⟩ := Finset.mem_filter.mp hF
  have hf := mem_facets.mp hF
  have hd : 0 < e (A.axis S F) := axis_pos_off hf hx hxf
  obtain ⟨hm,hz'⟩ := (evalCone_iff hr hs).mp hz
  have hr0 : 0 ≤ r F := div_nonneg (hz' F hf) hd.le
  let w := z - r F • e
  have he (v : A.Space S) : w v = z v - r F * e v := by simp [w]
  have hw0 : w (A.axis S F) = 0 := by
    rw [he]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hd.ne').symm
  have hw (G : Finset L) (hg : A.MaxFace G S) : 0 ≤ w (A.axis S G) := by
    rw [he]
    by_cases h : x ∈ G
    · rw [show e (A.axis S G) = 0 from axis_zero_on hg h,mul_zero,sub_zero]
      exact hz' G hg
    exact sub_nonneg.mpr ((le_div_iff₀ (axis_pos_off hg hx h)).mp
      (hmin G (Finset.mem_filter.mpr ⟨mem_facets.mpr hg,h⟩)))
  have hw' := positive_eval hr hs w hw
  have hw₁ : 0 ≤ w (A.unitVec S) := hw' _
    (fun i hi => by rw [ev_apply,A.at_unit hi]; exact zero_le_one)
  have hw₂ : w (A.unitVec S) ≤ 1 - r F := by
    rw [he,show e (A.unitVec S) = 1 from A.at_unit hx,mul_one]
    exact sub_le_sub hm le_rfl
  obtain ⟨y,hy,hy'⟩ := evalCone_scaled hf.1.1 hw₂ (positive_on_facet hf hw' hw0)
  refine ⟨1 - r F,⟨hw₁.trans hw₂,sub_le_self 1 hr0⟩,y,hy,?_⟩
  rw [← hy',sub_sub_cancel]
  change z = r F • e + (z - r F • e)
  abel

theorem pyramid_union (hr : A.Reached S) (hs : 1 < S.card) (hx : x ∈ S) :
    A.evalCone S S = ⋃ F ∈ (A.facets S).filter (fun F => x ∉ F), A.pyramid S x F := by
  ext z
  rw [mem_iUnion₂]
  constructor
  · intro hz
    obtain ⟨G,hg,he⟩ := pyramid_hit hr hs hx hz
    exact ⟨G,hg,he⟩
  · rintro ⟨G,hg,he⟩
    exact pyramid_subset (mem_facets.mp (Finset.mem_filter.mp hg).1) hx he

#print axioms evalCone_scaled
#print axioms evalCone_iff
#print axioms pyramid_union

end Winter.Cloud


