import WinterHanner
import WinterTheorem

/-!
Geometric Hanner faces in arbitrary ambient spaces. The witnessing Hanner
polytope may have larger dimension. Using a witness in Type 0 causes no
loss, by the finite coordinate construction in HannerFace.of_exposed.
-/
noncomputable section
open Set Module
open scoped Classical Pointwise
namespace Winter
variable {E U : Type*}

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {P F : Set E} {Q G : Set U}

theorem Hanner.linear_image (h : Hanner P) (f : E →ₗ[ℝ] U) (hi : Function.Injective f) :
    Hanner (f '' P) := by
  induction h with
  | point => simpa using (Hanner.point (E := U))
  | segment x =>
    rw [f.image_convexHull,image_insert_eq,image_singleton,map_neg]
    exact Hanner.segment (f x)
  | product _ _ hd hp hq =>
    rw [image_add]
    refine Hanner.product hp hq ?_
    rw [← Submodule.map_span,← Submodule.map_span]
    exact Submodule.disjoint_map hi hd
  | free _ _ hd hp hq =>
    rw [f.image_convexHull,image_union]
    refine Hanner.free hp hq ?_
    rw [← Submodule.map_span,← Submodule.map_span]
    exact Submodule.disjoint_map hi hd

theorem disjoint_inclusions (P : Set E) (Q : Set U) :
    Disjoint (Submodule.span ℝ (LinearMap.inl ℝ E U '' P))
      (Submodule.span ℝ (LinearMap.inr ℝ E U '' Q)) := by
  rw [← Submodule.map_span,← Submodule.map_span,Submodule.disjoint_def]
  rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
  have h : (0,y) = (x,0) := he
  have hx := congrArg Prod.fst h
  change (0:E) = x at hx
  rw [← hx,map_zero]

theorem Hanner.prod (hp : Hanner P) (hq : Hanner Q) : Hanner (P ×ˢ Q) := by
  have he : P ×ˢ Q = LinearMap.inl ℝ E U '' P + LinearMap.inr ℝ E U '' Q := by
    ext ⟨x,y⟩
    constructor
    · exact fun h => mem_add.mpr ⟨_,mem_image_of_mem _ h.1,_,mem_image_of_mem _ h.2,
        by simp⟩
    intro h
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,he⟩ := mem_add.mp h
    simp at he
    exact ⟨he.1 ▸ ha,he.2 ▸ hb⟩
  rw [he]
  exact Hanner.product (hp.linear_image _ LinearMap.inl_injective)
    (hq.linear_image _ LinearMap.inr_injective) (disjoint_inclusions _ _)

theorem Hanner.free_prod (hp : Hanner P) (hq : Hanner Q) :
    Hanner (convexHull ℝ (LinearMap.inl ℝ E U '' P ∪ LinearMap.inr ℝ E U '' Q)) :=
  Hanner.free (hp.linear_image _ LinearMap.inl_injective)
    (hq.linear_image _ LinearMap.inr_injective) (disjoint_inclusions _ _)

theorem exposed_product (hf : IsExposed ℝ P F) (hg : IsExposed ℝ Q G) :
    IsExposed ℝ (P ×ˢ Q) (F ×ˢ G) := by
  rintro ⟨⟨x,y⟩,hx,hy⟩
  obtain ⟨l,hl⟩ := hf ⟨x,hx⟩
  obtain ⟨m,hm⟩ := hg ⟨y,hy⟩
  refine ⟨l.coprod m,?_⟩
  rw [hl,hm]
  ext ⟨a,b⟩
  constructor
  · rintro ⟨⟨ha,h₁⟩,hb,h₂⟩
    refine ⟨⟨ha,hb⟩,?_⟩
    rintro ⟨c,d⟩ ⟨hc,hd⟩
    exact add_le_add (h₁ c hc) (h₂ d hd)
  rintro ⟨⟨ha,hb⟩,h⟩
  refine ⟨⟨ha,?_⟩,hb,?_⟩
  · intro z hz
    simpa using h (z,b) ⟨hz,hb⟩
  intro z hz
  simpa using h (a,z) ⟨ha,hz⟩

/-- Affinely equivalent to a nonempty exposed face of a Hanner polytope,
including the whole polytope. The inverse identity is needed on F only. -/
def HannerFace (K : Set E) : Prop :=
  ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D) (_ : FiniteDimensional ℝ D)
    (A B : Set D) (f : D →ᵃ[ℝ] E) (g : E →ᵃ[ℝ] D),
    Hanner A ∧ IsExposed ℝ A B ∧ B.Nonempty ∧ f '' B = K ∧ ∀ x ∈ B, g (f x) = x

namespace HannerFace

theorem nonempty (h : HannerFace P) : P.Nonempty := by
  obtain ⟨_,_,_,_,_,_,f,_,_,_,hn,rfl,_⟩ := h
  exact hn.image f

theorem hull (h : HannerFace P) : ∃ S : Finset E, P = convexHull ℝ (S : Set E) := by
  obtain ⟨_,_,_,_,_,B,f,_,ha,hb,_,rfl,_⟩ := h
  obtain ⟨T,ht⟩ := ha.central.hull
  rw [ht] at hb
  refine ⟨(T.filter (· ∈ B)).image f,?_⟩
  rw [Finset.coe_image,← f.image_convexHull,exposed_hull hb]

theorem extendsEffects (h : HannerFace P) : ExtendsEffects P := by
  obtain ⟨_,_,_,_,_,_,f,g,ha,hb,_,rfl,hi⟩ := h
  exact (ha.face_extendsEffects hb).affine_image f g hi

theorem of_exposed [FiniteDimensional ℝ E] (hp : Hanner P)
    (hf : IsExposed ℝ P F) (hn : F.Nonempty) : HannerFace F := by
  let V := Fin (finrank ℝ E) → ℝ
  let e : E ≃ₗ[ℝ] V := (finBasis ℝ E).equivFun
  have he : IsExposed ℝ (e '' P) (e '' F) := by
    obtain ⟨l,hl⟩ := hf hn
    intro _
    refine ⟨l.comp e.symm.toLinearMap.toContinuousLinearMap,?_⟩
    rw [hl]
    ext y
    constructor
    · rintro ⟨x,⟨hx,hm⟩,rfl⟩
      refine ⟨mem_image_of_mem _ hx,?_⟩
      rintro _ ⟨z,hz,rfl⟩
      change l (e.symm (e z)) ≤ l (e.symm (e x))
      simpa using hm z hz
    rintro ⟨⟨x,hx,rfl⟩,hm⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    intro z hz
    have hh := hm (e z) (mem_image_of_mem _ hz)
    change l (e.symm (e z)) ≤ l (e.symm (e x)) at hh
    simpa using hh
  refine ⟨V,_,_,inferInstance,e '' P,e '' F,e.symm.toLinearMap.toAffineMap,e.toLinearMap.toAffineMap,
    hp.linear_image e.toLinearMap e.injective,he,hn.image _,?_,?_⟩
  · change e.symm '' (e '' F) = F
    rw [image_image]
    simp
  exact fun x _ => e.apply_symm_apply x

theorem of_hanner [FiniteDimensional ℝ E] (hp : Hanner P) : HannerFace P :=
  of_exposed hp (.refl _) ⟨0,hp.central.zero⟩

theorem affine_image (hp : HannerFace P) (f : E →ᵃ[ℝ] U) (g : U →ᵃ[ℝ] E)
    (hi : ∀ x ∈ P, g (f x) = x) : HannerFace (f '' P) := by
  obtain ⟨D,hD,hD',hD'',A,B,a,b,ha,hb,hn,rfl,he⟩ := hp
  refine ⟨D,hD,hD',hD'',A,B,f.comp a,b.comp g,ha,hb,hn,?_,?_⟩
  · rw [image_image]
    rfl
  intro x hx
  change b (g (f (a x))) = x
  rw [hi _ (mem_image_of_mem _ hx),he x hx]

theorem prod (hp : HannerFace P) (hq : HannerFace Q) : HannerFace (P ×ˢ Q) := by
  obtain ⟨D,_,_,_,A,B,a,b,ha,hb,hn,rfl,he⟩ := hp
  obtain ⟨V,_,_,_,C,J,c,d,hc,hj,hm,rfl,he'⟩ := hq
  refine ⟨D × V,_,_,inferInstance,_,_,a.prodMap c,b.prodMap d,ha.prod hc,exposed_product hb hj,
    hn.prod hm,?_,?_⟩
  · ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨p,q⟩,⟨hp,hq⟩,e⟩
      exact ⟨⟨p,hp,congrArg Prod.fst e⟩,⟨q,hq,congrArg Prod.snd e⟩⟩
    rintro ⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩
    exact ⟨(p,q),⟨hp,hq⟩,rfl⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  exact Prod.ext (he x hx) (he' y hy)

theorem singleton (x : E) : HannerFace {x} := by
  let f := AffineMap.const ℝ ℝ x
  let g := AffineMap.const ℝ E (0:ℝ)
  have h : HannerFace ({0} : Set ℝ) := of_hanner Hanner.point
  have he := h.affine_image f g (fun z hz => (show z = 0 from hz).symm)
  rw [image_singleton] at he
  exact he

/-- The summands need not pass through the origin. Independence of their
direction spaces is sufficient. -/
theorem sum {R : Set E} (hp : HannerFace P) (hr : HannerFace R)
    (hd : Disjoint (vectorSpan ℝ P) (vectorSpan ℝ R)) : HannerFace (P+R) := by
  let A := vectorSpan ℝ P
  let B := vectorSpan ℝ R
  let t := A.subtype.coprod B.subtype
  have ht : LinearMap.ker t = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x,y⟩ h
    change (x : E) + (y : E) = 0 at h
    have hz := eq_neg_of_add_eq_zero_left h
    have hx : (x : E) = 0 :=
      Submodule.disjoint_def.mp hd x x.property (hz.symm ▸ B.neg_mem y.property)
    have hy : (y : E) = 0 := by simpa [hx] using h
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  obtain ⟨w,hw⟩ := t.exists_leftInverse_of_injective ht
  let l := (A.subtype.prodMap B.subtype).comp w
  let f := ((LinearMap.id : E →ₗ[ℝ] E).coprod LinearMap.id).toAffineMap
  obtain ⟨x,hx⟩ := hp.nonempty
  obtain ⟨y,hy⟩ := hr.nonempty
  let g : E →ᵃ[ℝ] E × E := ⟨fun z => l (z-(x+y)) + (x,y),l,by
    intro p v
    change l (v+p-(x+y)) + (x,y) = l v + (l (p-(x+y)) + (x,y))
    rw [add_sub_assoc,map_add,add_assoc]⟩
  have hh : f '' (P ×ˢ R) = P+R := by
    ext z
    constructor
    · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
      exact mem_add.mpr ⟨a,ha,b,hb,rfl⟩
    intro hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    exact ⟨(a,b),⟨ha,hb⟩,rfl⟩
  rw [← hh]
  apply (hp.prod hr).affine_image f g
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  let z : A × B := (⟨a-x,vsub_mem_vectorSpan ℝ ha hx⟩,⟨b-y,vsub_mem_vectorSpan ℝ hb hy⟩)
  have he : t z = a+b-(x+y) := by
    change a-x+(b-y) = _
    abel
  change l (a+b-(x+y)) + (x,y) = (a,b)
  rw [← he]
  change A.subtype.prodMap B.subtype ((w.comp t) z) + (x,y) = (a,b)
  rw [hw]
  change (a-x+x,b-y+y) = (a,b)
  simp
end HannerFace
end

section Equality
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem HannerFace.flag_equality {S : Finset E} (hp : HannerFace (convexHull ℝ (S : Set E)))
    (hs : affineSpan ℝ (S : Set E) = ⊤) :
    W (convexHull ℝ (S : Set E)) = flagCount (convexHull ℝ (S : Set E)) :=
  (flag_equality_iff hs).mpr hp.extendsEffects

theorem HannerFace.equality {K : Set E} (hp : HannerFace K) (hs : affineSpan ℝ K = ⊤) :
    W K = flagCount K := by
  obtain ⟨S,rfl⟩ := hp.hull
  rw [affineSpan_convexHull] at hs
  exact hp.flag_equality hs

#print axioms HannerFace.of_exposed
#print axioms HannerFace.prod
#print axioms HannerFace.sum
#print axioms HannerFace.extendsEffects
#print axioms HannerFace.flag_equality
#print axioms HannerFace.equality
end Equality
end Winter
