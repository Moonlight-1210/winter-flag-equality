import WinterDecompose

/-! A single induction parameter valid under relative polarity, coordinate
changes and affine retraction across ambient spaces of different dimensions. -/
noncomputable section
open scoped Classical
open Set Module
namespace Winter
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev dimK (K : Set E) := finrank ℝ (vectorSpan ℝ K)

def FiniteHull (K : Set E) := ∃ S : Finset E, K = convexHull ℝ (S : Set E)

structure Minimal (K : Set E) : Prop where
  hull : FiniteHull K
  nonempty : K.Nonempty
  sharp : ExtendsEffects K
  bad : ¬ HannerFace K
  smaller : ∀ {D : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {T : Set D},
    FiniteHull T → T.Nonempty → ExtendsEffects T → dimK T < dimK K → HannerFace T

variable [FiniteDimensional ℝ E] {K G : Set E}

/-- Proper exposed faces have strictly smaller intrinsic dimension. -/
theorem dimK_strict (h : IsExposed ℝ K G) (hn : G.Nonempty) (hs : G ⊂ K) :
    dimK G < dimK K := by
  obtain ⟨l,hl⟩ := h hn
  obtain ⟨p,hp⟩ := hn
  obtain ⟨q,hq,hq'⟩ := Set.not_subset.mp hs.2
  have he : ∀ x ∈ G, ∀ y ∈ K, l y ≤ l x := by
    intro x hx
    rw [hl] at hx
    exact hx.2
  have hk : vectorSpan ℝ G ≤ LinearMap.ker l.toLinearMap := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp,Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    change l (x-p) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (le_antisymm (he p hp x (h.subset hx)) (he x hx p (h.subset hp)))
  apply Submodule.finrank_lt_finrank_of_lt
  refine ⟨vectorSpan_mono ℝ h.subset,?_⟩
  intro hle
  have hh : l (q-p) = 0 := hk (hle (vsub_mem_vectorSpan ℝ hq (h.subset hp)))
  rw [map_sub] at hh
  apply hq'
  rw [hl]
  exact ⟨hq,fun y hy => (he p hp y hy).trans_eq (sub_eq_zero.mp hh).symm⟩

theorem ExtendsEffects.on_face (he : ExtendsEffects K) (hk : FiniteHull K)
    (h : IsExposed ℝ K G) : ExtendsEffects G := by
  obtain ⟨S,rfl⟩ := hk
  intro F inst hf u hu
  obtain ⟨v,hv,ha,hb⟩ := he F (exposed_trans h hf) u hu
  exact ⟨v,hv,ha,fun _ hx => hb _ (h.subset hx)⟩

omit [FiniteDimensional ℝ E] in
theorem FiniteHull.face (hk : FiniteHull K) (h : IsExposed ℝ K G) : FiniteHull G := by
  obtain ⟨S,rfl⟩ := hk
  exact ⟨_,(exposed_hull h).symm⟩

theorem Minimal.proper (m : Minimal K) (G) (h : IsExposed ℝ K G)
    (hn : G.Nonempty) (hs : G ⊂ K) : HannerFace G :=
  m.smaller (m.hull.face h) hn (m.sharp.on_face m.hull h) (dimK_strict h hn hs)

theorem Minimal.facet {S F : Finset E} (m : Minimal (convexHull ℝ (S : Set E)))
    (hn : ¬ HasCenter (convexHull ℝ (S : Set E)))
    (h : (polytope S).MaxFace F (vertices S)) :
    HasCenter (convexHull ℝ (F : Set E)) ∨ ProductShape (convexHull ℝ (F : Set E)) :=
  facet_reduction m.sharp m.proper m.bad hn h

def BadDim (n : ℕ) : Prop :=
  ∃ (D : Type u) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D)
    (_ : FiniteDimensional ℝ D) (T : Set D), FiniteHull T ∧ T.Nonempty ∧
    ExtendsEffects T ∧ ¬ HannerFace T ∧ dimK T = n

theorem minimal_exists (hk : FiniteHull K) (hn : K.Nonempty)
    (he : ExtendsEffects K) (hb : ¬ HannerFace K) :
    ∃ (D : Type u) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D)
      (_ : FiniteDimensional ℝ D) (T : Set D), Minimal T ∧ dimK T ≤ dimK K := by
  have ex : ∃ n, BadDim.{u} n :=
    ⟨dimK K,E,inferInstance,inferInstance,inferInstance,K,hk,hn,he,hb,rfl⟩
  obtain ⟨D,_,_,_,T,hf,ht,hx,hbad,hd⟩ := Nat.find_spec ex
  refine ⟨D,_,_,inferInstance,T,⟨hf,ht,hx,hbad,?_⟩,?_⟩
  · intro U _ _ _ A ha ha' he' hl
    by_contra h
    exact Nat.find_min ex (hd ▸ hl : dimK A < Nat.find ex)
      ⟨U,inferInstance,inferInstance,inferInstance,A,ha,ha',he',h,rfl⟩
  rw [hd]
  exact Nat.find_min' ex ⟨E,inferInstance,inferInstance,inferInstance,K,hk,hn,he,hb,rfl⟩

#print axioms Minimal.proper
#print axioms Minimal.facet
#print axioms minimal_exists
end Winter

namespace Winter
universe u
variable {E D : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {K : Set E}

theorem FiniteHull.image (h : FiniteHull K) (f : E →ᵃ[ℝ] D) : FiniteHull (f '' K) := by
  obtain ⟨S,rfl⟩ := h
  exact ⟨S.image f,by rw [Finset.coe_image,f.image_convexHull]⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]

omit [FiniteDimensional ℝ D] in
theorem dimK_image_le (K : Set E) (f : E →ᵃ[ℝ] D) : dimK (f '' K) ≤ dimK K := by
  unfold dimK
  rw [← f.map_vectorSpan]
  exact Submodule.finrank_map_le _ _

omit [FiniteDimensional ℝ D] in
theorem Minimal.image (m : Minimal K) (f : E →ᵃ[ℝ] D) (g : D →ᵃ[ℝ] E)
    (hi : ∀ x ∈ K, g (f x) = x) : Minimal (f '' K) := by
  have hv : ∀ x ∈ f '' K, f (g x) = x := by
    rintro _ ⟨x,hx,rfl⟩
    rw [hi x hx]
  have he : g '' (f '' K) = K := by
    rw [image_image]
    exact (Set.image_congr (g := id) hi).trans (Set.image_id _)
  refine ⟨m.hull.image f,m.nonempty.image f,m.sharp.affine_image f g hi,?_,?_⟩
  · intro h
    exact m.bad (he ▸ h.affine_image g f hv)
  intro U _ _ _ A ha hn hx hd
  exact m.smaller ha hn hx (hd.trans_le (dimK_image_le K f))

/-- Full-dimensional Euclidean coordinates for the minimal obstruction.
The selected point is sent to zero. -/
theorem Minimal.realize (m : Minimal K) (hd : dimK K = finrank ℝ D) :
    ∃ S : Finset D, affineSpan ℝ (S : Set D) = ⊤ ∧ Minimal (convexHull ℝ (S : Set D)) := by
  let U := vectorSpan ℝ K
  let e : U ≃ₗ[ℝ] D := LinearEquiv.ofFinrankEq _ _ hd
  obtain ⟨r,hr⟩ := U.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨p,hp⟩ := m.nonempty
  let f := (e.toLinearMap.comp r).toAffineMap.comp (AffineMap.id ℝ E - AffineMap.const ℝ E p)
  let g := (U.subtype.comp e.symm.toLinearMap).toAffineMap + AffineMap.const ℝ D p
  have hinv (x) (hx : x ∈ K) : g (f x) = x := by
    let v : U := ⟨x-p,vsub_mem_vectorSpan ℝ hx hp⟩
    have h : r (U.subtype v) = v := LinearMap.congr_fun hr v
    change U.subtype (e.symm (e (r (U.subtype v)))) + p = x
    rw [e.symm_apply_apply,h]
    exact sub_add_cancel x p
  have hm := m.image f g hinv
  have he : g '' (f '' K) = K := by
    rw [image_image]
    exact (Set.image_congr (g := id) hinv).trans (Set.image_id _)
  have hd' : dimK (f '' K) = finrank ℝ D := by
    apply le_antisymm (Submodule.finrank_le _)
    rw [← hd]
    have hle := dimK_image_le (f '' K) g
    rw [he] at hle
    exact hle
  have hf : affineSpan ℝ (f '' K) = ⊤ := by
    apply (AffineSubspace.direction_eq_top_iff_of_nonempty
      ((affineSpan_nonempty ℝ).mpr hm.nonempty)).mp
    rw [direction_affineSpan]
    exact Submodule.eq_top_of_finrank_eq hd'
  obtain ⟨S,hS⟩ := hm.hull
  rw [hS,affineSpan_convexHull] at hf
  exact ⟨S,hf,hS ▸ hm⟩

theorem minimal_euclidean (m : Minimal K) :
    ∃ (D : Type u) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℝ D)
      (_ : FiniteDimensional ℝ D) (S : Finset D),
      affineSpan ℝ (S : Set D) = ⊤ ∧ Minimal (convexHull ℝ (S : Set D)) := by
  let V := EuclideanSpace ℝ (ULift.{u} (Fin (dimK K)))
  have hd : dimK K = finrank ℝ V := by simp [V,finrank_euclideanSpace]
  exact ⟨V,inferInstance,inferInstance,inferInstance,m.realize hd⟩

#print axioms Minimal.image
#print axioms Minimal.realize
#print axioms minimal_euclidean
end Winter
