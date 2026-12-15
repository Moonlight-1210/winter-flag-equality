import WinterHannerPolar
import WinterJoinStep
import WinterRetract

/-!
Central symmetry and a join facet yield a free sum in the original
space. Its polar is a Minkowski sum of independent low-dimensional
summands. Each summand inherits extension by a genuine linear retraction.
-/
noncomputable section
open Set
open scoped Classical RealInnerProductSpace Pointwise
namespace Winter
open Makai
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P Q : Set E} {S F B : Finset E}

namespace CentralJoin

theorem span_full (h : affineSpan ℝ P = ⊤) : Submodule.span ℝ P = ⊤ := by
  have hs : affineSpan ℝ P ≤ (Submodule.span ℝ P).toAffineSubspace :=
    affineSpan_le.mpr Submodule.subset_span
  rw [h] at hs
  exact top_unique (fun x _ => hs (show x ∈ (⊤ : AffineSubspace ℝ E) by trivial))

omit [InnerProductSpace ℝ E] in
theorem neg_mem (hsym : -P = P) {x : E} (hx : x ∈ P) : -x ∈ P := by
  rw [← hsym]
  exact Set.neg_mem_neg.mpr hx

theorem neg_vertex (hsym : -convexHull ℝ (S : Set E) = convexHull ℝ (S : Set E))
    {x : E} (hx : x ∈ vertices S) : -x ∈ vertices S := by
  rw [mem_vertices] at hx ⊢
  refine ⟨neg_mem hsym hx.1,?_⟩
  rintro y hy z hz ⟨a,b,ha,hb,h,he⟩
  have hn := hx.2 (neg_mem hsym hy) (neg_mem hsym hz)
    ⟨a,b,ha,hb,h,by rw [smul_neg,smul_neg,← neg_add,he,neg_neg]⟩
  exact neg_eq_iff_eq_neg.mp hn

variable [FiniteDimensional ℝ E]

/-- Centering the two levels at the origin gives both the antipodal
vertex description and a linear objective equal to one on the facet. -/
theorem layers (hsym : -convexHull ℝ (S : Set E) = convexHull ℝ (S : Set E))
    (he : ExtendsEffects (convexHull ℝ (S : Set E)))
    (h : (polytope S).MaxFace F (vertices S)) :
    (vertices S : Set E) = (F : Set E) ∪ -(F : Set E) ∧
      ∃ l : E →ₗ[ℝ] ℝ, ∀ x ∈ F, l x = 1 := by
  have hc : (polytope S).model.Cover := (cover_iff_extendsEffects S).mpr he
  obtain ⟨u,⟨l,c,hl⟩,h0,h1⟩ := Cloud.height_one hc .root h
  have hb (x : E) (hx : x ∈ vertices S) : 0 ≤ u x ∧ u x ≤ 1 := by
    by_cases hf : x ∈ F
    · simp [h0 _ hf]
    rw [show u x = 1 from h1 ⟨x,hx,hf⟩]; norm_num
  have hn (x : E) : u x + u (-x) = 2*c := by
    rw [hl,hl,map_neg]
    ring
  obtain ⟨x,hx⟩ := h.1.2.1
  obtain ⟨y,hy⟩ := Finset.sdiff_nonempty.mpr h.2.1.2
  obtain ⟨hy,hy'⟩ := Finset.mem_sdiff.mp hy
  have hc' : 2*c = 1 := by
    have hy1 : u y = 1 := h1 ⟨y,hy,hy'⟩
    linarith [h0 x hx,hn x,hn y,(hb _ (neg_vertex hsym (h.1.1 hx))).2,
      (hb _ (neg_vertex hsym hy)).1]
  constructor
  · ext z
    rw [mem_union,Set.mem_neg]
    constructor
    · intro hz
      by_cases hz' : z ∈ F
      · exact .inl hz'
      right
      by_contra hn'
      have h₁ : u z = 1 := h1 ⟨z,hz,hz'⟩
      have h₂ : u (-z) = 1 := h1 ⟨-z,neg_vertex hsym hz,hn'⟩
      linarith [hn z]
    rintro (hz|hz)
    · exact h.1.1 hz
    simpa using neg_vertex hsym (h.1.1 hz)
  refine ⟨(-2:ℝ) • l,fun z hz => ?_⟩
  change -2 * l z = 1
  linarith [h0 z hz,hl z]

omit [FiniteDimensional ℝ E] in
theorem disjoint (hb : (polytope S).Detaches B F)
    (l : E →ₗ[ℝ] ℝ) (hl : ∀ x ∈ F, l x = 1) :
    Disjoint (Submodule.span ℝ (B : Set E)) (Submodule.span ℝ (↑(F \ B) : Set E)) := by
  rw [Submodule.disjoint_def]
  intro y hy hy'
  let u := (innerₗ E).flip y
  obtain ⟨v,⟨g,c,hg⟩,he⟩ := hb.2.2 (fun z => u z) ⟨u,0,by simp⟩
  let w := g + c • l
  have hw (x : E) (hx : x ∈ F) : w x = if x ∈ B then u x else 0 := by
    rw [← he x hx,hg]
    simp [w,hl x hx]
  have hm : Submodule.span ℝ (B : Set E) ≤ LinearMap.ker (w-u) := by
    apply Submodule.span_le.mpr
    intro x hx
    change w x - u x = 0
    rw [hw _ (hb.2.1.1 hx),if_pos (show x ∈ B from hx),sub_self]
  have hn : Submodule.span ℝ (↑(F \ B) : Set E) ≤ LinearMap.ker w := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
    exact (hw x hx).trans (if_neg hx')
  have h₁ : w y - u y = 0 := hm hy
  have h₂ : w y = 0 := hn hy'
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (show u y = 0 by linarith)

omit [FiniteDimensional ℝ E] in
theorem projection (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q)) :
    ∃ f : E →ₗ[ℝ] E, (∀ p ∈ P, f p = p) ∧ ∀ q ∈ Q, f q = 0 := by
  let U := Submodule.span ℝ P
  let V := Submodule.span ℝ Q
  let t := U.subtype.coprod V.subtype
  have ht : LinearMap.ker t = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x,y⟩ h
    change (x : E) + (y : E) = 0 at h
    have hz := eq_neg_of_add_eq_zero_left h
    have hx : (x : E) = 0 :=
      Submodule.disjoint_def.mp hd x x.property (hz.symm ▸ V.neg_mem y.property)
    have hy : (y : E) = 0 := by simpa [hx] using h
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  obtain ⟨w,hw⟩ := t.exists_leftInverse_of_injective ht
  let f := U.subtype.comp ((LinearMap.fst ℝ U V).comp w)
  have he (x : U) (y : V) : f ((x:E) + (y:E)) = x := by
    change U.subtype ((w.comp t) (x,y)).1 = _
    rw [hw]
    rfl
  refine ⟨f,fun x hx => ?_,fun y hy => ?_⟩
  · simpa using he ⟨x,Submodule.subset_span hx⟩ 0
  simpa using he 0 ⟨y,Submodule.subset_span hy⟩

/-- Passage to an independent Minkowski summand via linear projection. -/
theorem summand (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q))
    (h₀ : (0:E) ∈ Q) (hgen : convexHull ℝ (S : Set E) = P + Q)
    (he : ExtendsEffects (P + Q)) :
    (∃ R : Finset E, convexHull ℝ (R : Set E) = P) ∧ ExtendsEffects P := by
  obtain ⟨f,hp,hq⟩ := projection hd
  have hm : MapsTo f (P + Q) P := by
    intro x hx
    obtain ⟨p,hp',q,hq',rfl⟩ := Set.mem_add.mp hx
    rw [map_add,hp p hp',hq q hq',add_zero]
    exact hp'
  have hs : P ⊆ P + Q := fun x hx => Set.mem_add.mpr ⟨x,hx,0,h₀,add_zero x⟩
  refine ⟨⟨S.image f,?_⟩,?_⟩
  · rw [Finset.coe_image,← f.image_convexHull,hgen]
    exact Subset.antisymm hm.image_subset (fun x hx => ⟨x,hs hx,hp x hx⟩)
  exact he.retract f.toAffineMap (AffineMap.id ℝ E) f.continuous_of_finiteDimensional
    hm hs hp

theorem summand_hanner (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q))
    (h₀ : (0:E) ∈ Q) (hgen : convexHull ℝ (S : Set E) = P + Q)
    (he : ExtendsEffects (P + Q)) (hnp : P.Nonempty) (hsym : -P = P) (ht : Submodule.span ℝ P ≠ ⊤)
    (ih : ∀ R : Finset E, (convexHull ℝ (R : Set E)).Nonempty → Submodule.span ℝ (R : Set E) ≠ ⊤ →
      -convexHull ℝ (R : Set E) = convexHull ℝ (R : Set E) →
      ExtendsEffects (convexHull ℝ (R : Set E)) → Hanner (convexHull ℝ (R : Set E))) :
    Hanner P := by
  obtain ⟨⟨R,hr⟩,he'⟩ := summand hd h₀ hgen he
  have hs : Submodule.span ℝ (R : Set E) ≤ Submodule.span ℝ P :=
    Submodule.span_mono (by rw [← hr]; exact subset_convexHull ℝ _)
  have hn : Submodule.span ℝ (R : Set E) ≠ ⊤ := fun h => ht (top_unique (h ▸ hs))
  rw [← hr] at hsym he' hnp ⊢
  exact ih R hnp hn hsym he'




omit [FiniteDimensional ℝ E] in
theorem relative_symmetric (D : Submodule ℝ E) (h : -P = P) :
    -(relativePolar D P) = relativePolar D P := by
  ext x
  rw [Set.mem_neg]
  change (-x ∈ D ∧ -x ∈ polar P) ↔ (x ∈ D ∧ x ∈ polar P)
  rw [D.neg_mem_iff,← Set.mem_neg,polar_neg h]

omit [FiniteDimensional ℝ E] in
theorem relative_zero (D : Submodule ℝ E) (P : Set E) : (0:E) ∈ relativePolar D P :=
  ⟨D.zero_mem,fun _ _ => by simp⟩

omit [FiniteDimensional ℝ E] in
theorem relative_proper (P : Set E) (hq : ∃ x ∈ Q, x ≠ (0:E)) :
    Submodule.span ℝ (relativePolar (annihilate ⊤ Q) P) ≠ ⊤ := by
  obtain ⟨x,hx,hx'⟩ := hq
  have h : Submodule.span ℝ (relativePolar (annihilate ⊤ Q) P) ≤ annihilate ⊤ Q :=
    Submodule.span_le.mpr (fun _ hz => hz.1)
  intro he
  rw [he] at h
  exact hx' ((inner_self_eq_zero (𝕜 := ℝ)).mp ((show x ∈ annihilate ⊤ Q from
    h Submodule.mem_top).2 x hx))

/-- The free-sum induction step. The summands may be given by arbitrary
generating sets, without taking their convex hulls first. -/
theorem free_step (hs : affineSpan ℝ (S : Set E) = ⊤)
    (hsym : -convexHull ℝ (S : Set E) = convexHull ℝ (S : Set E))
    (he : ExtendsEffects (convexHull ℝ (S : Set E)))
    (hull : convexHull ℝ (P ∪ Q) = convexHull ℝ (S : Set E))
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q))
    (hp : -P = P) (hq : -Q = Q)
    (hp' : ∃ x ∈ P, x ≠ (0:E)) (hq' : ∃ x ∈ Q, x ≠ (0:E))
    (ih : ∀ R : Finset E, (convexHull ℝ (R : Set E)).Nonempty → Submodule.span ℝ (R : Set E) ≠ ⊤ →
      -convexHull ℝ (R : Set E) = convexHull ℝ (R : Set E) →
      ExtendsEffects (convexHull ℝ (R : Set E)) → Hanner (convexHull ℝ (R : Set E))) :
    Hanner (convexHull ℝ (S : Set E)) := by
  have hc := convex_convexHull ℝ (S : Set E)
  have hk := S.finite_toSet.isCompact_convexHull ℝ
  have h0 := symmetric_zero_interior hc hsym
    (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hs)
  obtain ⟨T,ht⟩ := polar_finitely_generated S.finite_toSet h0
  have he' := (extendsEffects_polar_iff hs hsym).mp he
  have hr : Represents (⊤ : Submodule ℝ E) (P ∪ Q) := by
    apply Represents.full
    apply span_full
    rw [← affineSpan_convexHull,hull,affineSpan_convexHull,hs]
  have hu := hr.free_dual hd
  rw [hull,show relativePolar ⊤ (convexHull ℝ (S : Set E)) =
    polar (convexHull ℝ (S : Set E)) by simp [relativePolar]] at hu
  have ht' := ht.trans hu
  rw [hu] at he'
  have hl := summand_hanner hr.disjoint_span (relative_zero _ _) ht' he'
    ⟨0,relative_zero _ _⟩ (relative_symmetric _ hp) (relative_proper _ hq') ih
  have hr' := summand_hanner hr.disjoint_span.symm (relative_zero _ _)
    (ht'.trans (add_comm _ _)) (by rw [add_comm]; exact he')
    ⟨0,relative_zero _ _⟩ (relative_symmetric _ hq) (relative_proper _ hp') ih
  have hd' : Hanner (polar (convexHull ℝ (S : Set E))) := by
    rw [hu]
    exact .product hl hr' hr.disjoint_span
  have hspan : Submodule.span ℝ (polar (convexHull ℝ (S : Set E))) = ⊤ := by
    apply span_full
    exact (polar_convex _).interior_nonempty_iff_affineSpan_eq_top.mp
      ⟨0,polar_zero_interior hk.isBounded⟩
  have hres := hd'.polar_of_span hspan
  rwa [bipolar hc hk.isClosed (interior_subset h0)] at hres

end CentralJoin

open CentralJoin
variable [FiniteDimensional ℝ E]

/-- A join facet of a sharp origin-symmetric polytope forces the Hanner
decomposition, using the symmetric classification only on lower-dimensional
polytopes in the same space. -/
theorem central_join_step (hs : affineSpan ℝ (S : Set E) = ⊤)
    (hsym : -convexHull ℝ (S : Set E) = convexHull ℝ (S : Set E))
    (he : ExtendsEffects (convexHull ℝ (S : Set E)))
    (h : (polytope S).MaxFace F (vertices S)) (hb : (polytope S).Detaches B F)
    (ih : ∀ R : Finset E, (convexHull ℝ (R : Set E)).Nonempty → Submodule.span ℝ (R : Set E) ≠ ⊤ →
      -convexHull ℝ (R : Set E) = convexHull ℝ (R : Set E) →
      ExtendsEffects (convexHull ℝ (R : Set E)) → Hanner (convexHull ℝ (R : Set E))) :
    Hanner (convexHull ℝ (S : Set E)) := by
  obtain ⟨hu,l,hl⟩ := layers hsym he h
  let Y := (B : Set E)
  let Z := (↑(F \ B) : Set E)
  have hyz : Y ∪ Z = (F : Set E) := by
    rw [show Y ∪ Z = ↑(B ∪ F \ B) from (Finset.coe_union _ _).symm,
      Finset.union_sdiff_of_subset hb.2.1.1]
  have hgen : (Y ∪ -Y) ∪ (Z ∪ -Z) = (vertices S : Set E) := by
    rw [hu,← hyz]
    ext x
    simp only [mem_union,Set.mem_neg]
    tauto
  have hd : Disjoint (Submodule.span ℝ (Y ∪ -Y)) (Submodule.span ℝ (Z ∪ -Z)) := by
    rw [Submodule.span_union,Submodule.span_union,Submodule.span_neg,Submodule.span_neg,
      sup_idem,sup_idem]
    exact CentralJoin.disjoint hb l hl
  have ns (V : Set E) : -(V ∪ -V) = V ∪ -V := by
    ext x
    simp only [Set.mem_neg,mem_union,neg_neg,or_comm]
  have hn (x : E) (hx : x ∈ F) : x ≠ 0 := by
    intro he
    have he' := hl x hx
    rw [he,map_zero] at he'
    exact zero_ne_one he'
  obtain ⟨y,hy⟩ := hb.1
  obtain ⟨z,hz⟩ := Finset.sdiff_nonempty.mpr hb.2.1.2
  exact free_step hs hsym he (by rw [hgen,vertices_hull]) hd (ns Y) (ns Z)
    ⟨y,Or.inl hy,hn y (hb.2.1.1 hy)⟩ ⟨z,Or.inl hz,hn z (Finset.mem_sdiff.mp hz).1⟩ ih

#print axioms CentralJoin.layers
#print axioms CentralJoin.summand
#print axioms CentralJoin.free_step
#print axioms central_join_step
end Winter



