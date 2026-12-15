import WinterReduction

/-! Affine coordinates for a product facet in an arbitrary finite hull.
No assumption is made about a compatible choice of inner products. -/
noncomputable section
open scoped Pointwise Classical
open Set Module
namespace Winter
universe u
variable {E X Y : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S F : Finset E} {P A B : Set E}

theorem push_exposed [FiniteDimensional ℝ X] (h : IsExposed ℝ P A)
    (f : E →ᵃ[ℝ] X) (g : X →ᵃ[ℝ] E) (hi : ∀ x ∈ P, g (f x) = x) :
    IsExposed ℝ (f '' P) (f '' A) := by
  rintro ⟨_,x,hx,rfl⟩
  obtain ⟨l,hl⟩ := h ⟨x,hx⟩
  let m := (l.toLinearMap.comp g.linear).toContinuousLinearMap
  have hm (z) (hz : z ∈ P) : m (f z) = l z - l (g 0) := by
    have he : g (f z) = g.linear (f z) + g 0 := by simpa using g.map_vadd 0 (f z)
    rw [hi z hz] at he
    change l (g.linear (f z)) = _
    exact eq_sub_of_add_eq (by rw [← map_add,← he])
  refine ⟨m,?_⟩
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hp := h.subset hz
    refine ⟨mem_image_of_mem _ hp,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    rw [hm w hw,hm z hp]
    rw [hl] at hz
    linarith [hz.2 w hw]
  rintro ⟨⟨z,hz,rfl⟩,ht⟩
  refine ⟨z,?_,rfl⟩
  rw [hl]
  refine ⟨hz,fun w hw => ?_⟩
  have hh := ht (f w) (mem_image_of_mem _ hw)
  rw [hm w hw,hm z hz] at hh
  linarith

theorem finite_extreme_hull (h : FiniteHull P) :
    convexHull ℝ (P.extremePoints ℝ) = P := by
  obtain ⟨T,rfl⟩ := h
  have he : (vertices T : Set E) = (convexHull ℝ (T : Set E)).extremePoints ℝ := by
    ext x
    exact mem_vertices
  rw [← he,vertices_hull]

theorem intrinsic_coords (A : Set E) (a : E) (ha : a ∈ A) :
    ∃ f : E →ᵃ[ℝ] (vectorSpan ℝ A),
      (∀ x ∈ A, (f x : E) = x-a) ∧ vectorSpan ℝ (f '' A) = ⊤ := by
  let U := vectorSpan ℝ A
  obtain ⟨r,hr⟩ := U.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  let f := r.toAffineMap.comp (AffineMap.id ℝ E - AffineMap.const ℝ E a)
  have he (x) (hx : x ∈ A) : (f x : E) = x-a := by
    let u : U := ⟨x-a,vsub_mem_vectorSpan ℝ hx ha⟩
    have hu : r (U.subtype u) = u := LinearMap.congr_fun hr u
    exact congrArg U.subtype hu
  refine ⟨f,he,?_⟩
  apply top_unique
  intro u _
  have hsub : U ≤ (vectorSpan ℝ (f '' A)).map U.subtype := by
    conv => lhs; unfold U; rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    refine ⟨f x - f y,vsub_mem_vectorSpan ℝ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy),?_⟩
    change (f x : E) - (f y : E) = x-y
    rw [he x hx,he y hy]
    abel
  obtain ⟨w,hw,hw'⟩ := hsub u.property
  exact (U.subtype_injective hw') ▸ hw

theorem nontrivial_dir (h : A.Nontrivial) : Nontrivial (vectorSpan ℝ A) := by
  obtain ⟨x,hx,y,hy,hn⟩ := h
  exact ⟨⟨x-y,vsub_mem_vectorSpan ℝ hx hy⟩,0,fun he =>
    hn (sub_eq_zero.mp (congrArg Subtype.val he))⟩

#print axioms intrinsic_coords
end Winter

namespace Winter
universe u
open Cloud
variable {E D : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {S F : Finset E}

theorem affine_unique_on_layers (hc : (polytope S).model.Cover)
    (h : (polytope S).MaxFace F (vertices S)) {y : E} (hy : y ∈ vertices S) (hn : y ∉ F)
    (f g : E →ᵃ[ℝ] D) (hb : ∀ x ∈ F, f x = g x) (ht : f y = g y) :
    ∀ x ∈ convexHull ℝ (S : Set E), f x = g x := by
  have hm (l : D →ₗ[ℝ] ℝ) (u : E →ᵃ[ℝ] D) :
      (fun x => l (u x)) ∈ (polytope S).V := by
    refine ⟨l.comp u.linear,l (u 0),fun x => ?_⟩
    have he : u x = u.linear x + u 0 := by simpa using u.map_vadd 0 x
    simp [he]
  intro x hx
  by_contra hne
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.mpr hne)
  have hv : ∀ z ∈ vertices S, l (f z) = l (g z) := by
    intro z hz
    by_cases hzf : z ∈ F
    · rw [hb z hzf]
    have hh := agree_top hc .root h ((polytope S).V.sub_mem (hm l f) (hm l g))
      (by intro i hi; simp [hb i hi]) ⟨z,hz,hzf⟩ ⟨y,hy,hn⟩
    change l (f z) - l (g z) = l (f y) - l (g y) at hh
    rw [ht,sub_self] at hh
    exact sub_eq_zero.mp hh
  rw [← vertices_hull S] at hx
  have he := affine_agree_hull (hm l f) (hm l g) hv x hx
  rw [map_sub,he,sub_self] at hl
  exact zero_ne_one hl

theorem facet_height (hc : (polytope S).model.Cover)
    (h : (polytope S).MaxFace F (vertices S)) :
    ∃ t : E →ᵃ[ℝ] ℝ, (∀ z ∈ convexHull ℝ (F : Set E), t z = 0) ∧
      (∀ x ∈ vertices S, x ∉ F → t x = 1) := by
  obtain ⟨u,hu,hz,ho⟩ := height_one hc .root h
  obtain ⟨l,c,he⟩ := (show u ∈ affineSpace E from hu)
  let t := l.toAffineMap + AffineMap.const ℝ E c
  have ht (x) : u x = t x := he x
  refine ⟨t,?_,fun x hx hn => (ht x).symm.trans (ho ⟨x,hx,hn⟩)⟩
  intro x hx
  rw [← ht x]
  exact affine_agree_hull hu (affineSpace E).zero_mem hz x hx

#print axioms affine_unique_on_layers
#print axioms facet_height
end Winter

namespace Winter
universe u
open Cloud
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S F : Finset E} {A B : Set E}

/-- Construct the projection onto the two horizontal factors before
incorporating the height coordinate. -/
theorem base_coordinates
    (hd : Disjoint (vectorSpan ℝ A) (vectorSpan ℝ B)) :
    let U := vectorSpan ℝ A
    let V := vectorSpan ℝ B
    ∃ (r : E →ₗ[ℝ] U × V) (L : U × V →ₗ[ℝ] E),
      (∀ p, r (L p) = p) ∧ ∀ p : U × V, L p = (p.1 : E) + (p.2 : E) := by
  intro U V
  let L := U.subtype.coprod V.subtype
  have hi : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x,y⟩ he
    change (x : E) + y = 0 at he
    have hx : (x : E) = 0 := Submodule.disjoint_def.mp hd _ x.property (by
      rw [eq_neg_of_add_eq_zero_left he]; exact V.neg_mem y.property)
    have hy : (y : E) = 0 := by simpa [hx] using he
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  obtain ⟨r,hr⟩ := L.exists_leftInverse_of_injective hi
  exact ⟨r,L,fun p => LinearMap.congr_fun hr p,fun _ => rfl⟩

theorem prism_coordinates (hc : (polytope S).model.Cover)
    (h : (polytope S).MaxFace F (vertices S)) (na : A.Nonempty) (nb : B.Nonempty)
    (hd : Disjoint (vectorSpan ℝ A) (vectorSpan ℝ B))
    (he : convexHull ℝ (F : Set E) = A+B) :
    let U := vectorSpan ℝ A
    let V := vectorSpan ℝ B
    ∃ (f : E →ᵃ[ℝ] ℝ × U × V) (g : ℝ × U × V →ᵃ[ℝ] E)
      (j : E →ᵃ[ℝ] U) (k : E →ᵃ[ℝ] V),
      (∀ x ∈ convexHull ℝ (S : Set E), g (f x) = x) ∧
      (∀ x ∈ F, (f x).1 = 0) ∧
      (∀ x ∈ vertices S, x ∉ F → (f x).1 = 1) ∧
      (∀ x ∈ A, ∀ y ∈ B, f (x+y) = (0,j x,k y)) ∧
      vectorSpan ℝ (j '' A) = ⊤ ∧ vectorSpan ℝ (k '' B) = ⊤ := by
  intro U V
  obtain ⟨a,ha⟩ := na
  obtain ⟨b,hb⟩ := nb
  obtain ⟨j,hj,hJ⟩ := intrinsic_coords A a ha
  obtain ⟨k,hk,hK⟩ := intrinsic_coords B b hb
  obtain ⟨r,L,hL,hl⟩ := base_coordinates hd
  obtain ⟨t,ht,h1⟩ := facet_height hc h
  obtain ⟨y,hy⟩ := Finset.sdiff_nonempty.mpr h.2.1.2
  obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
  let o := a+b
  let d := y - o
  let R := r.toAffineMap.comp (AffineMap.id ℝ E - AffineMap.const ℝ E o)
  let f := t.prod R
  let e := d - L (r d)
  let W := (LinearMap.toSpanSingleton ℝ E e).coprod L
  let g := W.toAffineMap + AffineMap.const ℝ (ℝ × U × V) o
  have gform (s : ℝ) (p : U × V) : g (s,p) = s • e + L p + o := rfl
  have ff (x) (hx : x ∈ A) (z) (hz : z ∈ B) : f (x+z) = (0,j x,k z) := by
    apply Prod.ext
    · exact ht _ (he.symm ▸ mem_add.mpr ⟨x,hx,z,hz,rfl⟩)
    change r (x+z-o) = (j x,k z)
    have hh : x+z-o = L (j x,k z) := by
      rw [hl]
      change x+z-(a+b) = (j x : E) + (k z : E)
      rw [hj _ hx,hk _ hz]
      abel
    rw [hh,hL]
  refine ⟨f,g,j,k,?_,fun x hx => ht _ (subset_convexHull ℝ _ hx),h1,ff,hJ,hK⟩
  apply affine_unique_on_layers hc h hy hn (g.comp f) (AffineMap.id ℝ E)
  · intro x hx
    have hmem := he.subset (subset_convexHull ℝ (F : Set E) hx)
    obtain ⟨w,hw,z,hz,rfl⟩ := mem_add.mp hmem
    change g (f (w+z)) = w+z
    rw [ff w hw z hz,gform,zero_smul,zero_add,hl]
    change (j w : E) + (k z : E) + (a+b) = w+z
    rw [hj _ hw,hk _ hz]
    abel
  change g (t y,r d) = y
  rw [h1 _ hy hn,gform,one_smul]
  dsimp [e,d]
  abel

#print axioms prism_coordinates
end Winter

namespace Winter
universe u
variable {E X Y : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem finite_full_extremes {A : Set X} (h : FiniteHull A) (hn : A.Nonempty)
    (hs : vectorSpan ℝ A = ⊤) :
    (A.extremePoints ℝ).Nonempty ∧ vectorSpan ℝ (A.extremePoints ℝ) = ⊤ := by
  have he := finite_extreme_hull h
  constructor
  · rw [← convexHull_nonempty_iff (𝕜 := ℝ),he]
    exact hn
  rw [← direction_affineSpan,← affineSpan_convexHull,he,direction_affineSpan,hs]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem vertex_face {S : Finset E} {x} (hx : x ∈ vertices S) :
    IsExposed ℝ (convexHull ℝ (S : Set E)) {x} := by
  obtain ⟨u,hu,h0,hp⟩ := vertex_exposed hx
  have hh : (polytope S).Ex {x} (vertices S) :=
    ⟨Finset.singleton_subset_iff.mpr hx,Finset.singleton_nonempty x,u,hu,by simpa using h0,
      fun _ hz hn => hp _ hz (fun he => hn (Finset.mem_singleton.mpr he))⟩
  have he := exposed_of_cloud_ex hh
  rw [vertices_hull,Finset.coe_singleton,convexHull_singleton] at he
  exact he

def Rectangle (T : Finset (ℝ × X × Y)) (U : Set X) (V : Set Y) : Prop :=
  U.Nonempty ∧ V.Nonempty ∧ vectorSpan ℝ U = ⊤ ∧ vectorSpan ℝ V = ⊤ ∧
  (∀ x ∈ U, ∀ y ∈ V, ((0:ℝ),x,y) ∈ vertices T) ∧
  (∀ p ∈ vertices T, 0 ≤ p.1) ∧ ∃ p ∈ vertices T, p.1 = 1

theorem minimal_rectangle {S F : Finset E}
    (m : Minimal (convexHull ℝ (S : Set E))) (h : (polytope S).MaxFace F (vertices S))
    (hp : ProductShape (convexHull ℝ (F : Set E))) :
    ∃ (U V : Submodule ℝ E) (_ : Nontrivial U) (_ : Nontrivial V)
      (T : Finset (ℝ × U × V)) (P : Set U) (Q : Set V),
      Minimal (convexHull ℝ (T : Set (ℝ × U × V))) ∧ Rectangle T P Q := by
  obtain ⟨A,B,na,nb,ha,hb,hd,he⟩ := hp
  have hc : (polytope S).model.Cover := (cover_iff_extendsEffects S).mpr m.sharp
  obtain ⟨f,g,j,k,hi,h0,h1,hf,hj,hk⟩ :=
    prism_coordinates hc h na.nonempty nb.nonempty hd he
  let U := vectorSpan ℝ A
  let V := vectorSpan ℝ B
  let T := (vertices S).image f
  let P := j '' A
  let Q := k '' B
  have hT : convexHull ℝ (T : Set (ℝ × U × V)) =
      f '' convexHull ℝ (S : Set E) := by
    unfold T
    rw [Finset.coe_image,← f.image_convexHull,vertices_hull]
  have hp' : FiniteHull P := FiniteHull.image ha.hull j
  have hq' : FiniteHull Q := FiniteHull.image hb.hull k
  obtain ⟨np,sp⟩ := finite_full_extremes hp' (na.nonempty.image j) hj
  obtain ⟨nq,sq⟩ := finite_full_extremes hq' (nb.nonempty.image k) hk
  refine ⟨U,V,nontrivial_dir na,nontrivial_dir nb,T,P.extremePoints ℝ,Q.extremePoints ℝ,
    hT.symm ▸ m.image f g hi,np,nq,sp,sq,?_,?_,?_⟩
  · have hex := exposed_of_cloud_ex h.1
    rw [vertices_hull] at hex
    have hf' := push_exposed hex f g hi
    have hrect : f '' convexHull ℝ (F : Set E) = ({0}:Set ℝ) ×ˢ (P ×ˢ Q) := by
      rw [he]
      ext ⟨t,x,y⟩
      constructor
      · rintro ⟨z,hz,heq⟩
        obtain ⟨a,hA,b,hB,rfl⟩ := mem_add.mp hz
        rw [← heq,hf a hA b hB]
        exact ⟨rfl,mem_image_of_mem _ hA,mem_image_of_mem _ hB⟩
      rintro ⟨ht,⟨a,hA,rfl⟩,⟨b,hB,rfl⟩⟩
      exact ⟨a+b,mem_add.mpr ⟨a,hA,b,hB,rfl⟩,by rw [hf a hA b hB,show t = 0 from ht]⟩
    rw [hrect] at hf'
    intro x hx y hy
    rw [mem_vertices,hT]
    apply hf'.isExtreme.extremePoints_subset_extremePoints
    rw [extremePoints_prod,extremePoints_prod,extremePoints_singleton]
    exact ⟨rfl,hx,hy⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (show p ∈ T from
      extremePoints_convexHull_subset (mem_vertices.mp hp))
    by_cases hh : x ∈ F
    · exact (h0 x hh).ge
    exact (h1 x hx hh).symm ▸ zero_le_one
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr h.2.1.2
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  refine ⟨f x,?_,h1 x hx hn⟩
  have hv := push_exposed (vertex_face hx) f g hi
  rw [image_singleton] at hv
  rw [mem_vertices,hT]
  apply hv.isExtreme.extremePoints_subset_extremePoints
  rw [extremePoints_singleton]
  exact rfl

#print axioms minimal_rectangle
end Winter
