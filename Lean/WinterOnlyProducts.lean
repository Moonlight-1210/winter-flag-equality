import WinterCentralJoin
import WinterCentered
import WinterReduction

/-! Eliminate the central join alternative with the actual induction
hypothesis. Any counterexample yields a full Euclidean example for
which every facet is a noncentral nontrivial product of Hanner faces. -/
noncomputable section
open scoped Pointwise Classical
open Set Module
namespace Winter
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S F : Finset E} {K : Set E}

omit [FiniteDimensional ℝ E] in
theorem dimK_hull (S : Finset E) :
    dimK (convexHull ℝ (S : Set E)) = dimK (S : Set E) := by
  unfold dimK
  rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan]

omit [FiniteDimensional ℝ E] in
theorem dimK_full (hs : affineSpan ℝ (S : Set E) = ⊤) :
    dimK (convexHull ℝ (S : Set E)) = finrank ℝ E := by
  rw [dimK_hull,dimK,← direction_affineSpan,hs,AffineSubspace.direction_top,finrank_top]

theorem Minimal.central_lower (m : Minimal (convexHull ℝ (S : Set E)))
    (hs : affineSpan ℝ (S : Set E) = ⊤)
    (R : Finset E) (hn : (convexHull ℝ (R : Set E)).Nonempty)
    (hr : Submodule.span ℝ (R : Set E) ≠ ⊤)
    (hsym : -convexHull ℝ (R : Set E) = convexHull ℝ (R : Set E))
    (he : ExtendsEffects (convexHull ℝ (R : Set E))) :
    Hanner (convexHull ℝ (R : Set E)) := by
  have hv : vectorSpan ℝ (R : Set E) ≤ Submodule.span ℝ (R : Set E) := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
  have hd : dimK (convexHull ℝ (R : Set E)) < dimK (convexHull ℝ (S : Set E)) := by
    rw [dimK_hull R,dimK_full hs,← finrank_top ℝ E]
    exact (Submodule.finrank_mono hv).trans_lt
      (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hr))
  apply (m.smaller ⟨R,rfl⟩ hn he hd).centered
  intro x hx
  exact hsym.subset (Set.neg_mem_neg.mpr hx)

theorem Minimal.products (m : Minimal (convexHull ℝ (S : Set E)))
    (hs : affineSpan ℝ (S : Set E) = ⊤)
    (hc : HasCenter (convexHull ℝ (S : Set E)) →
      -convexHull ℝ (S : Set E) = convexHull ℝ (S : Set E))
    (h : (polytope S).MaxFace F (vertices S)) :
    ProductShape (convexHull ℝ (F : Set E)) := by
  rcases m.alternative h with hp | ⟨hcenter,B,hb⟩
  · exact hp
  have hh := central_join_step hs (hc hcenter) m.sharp h hb (m.central_lower hs)
  exact (m.bad (HannerFace.of_hanner hh)).elim

theorem Minimal.normalize (m : Minimal (convexHull ℝ (S : Set E)))
    (hs : affineSpan ℝ (S : Set E) = ⊤) :
    ∃ T : Finset E, affineSpan ℝ (T : Set E) = ⊤ ∧ Minimal (convexHull ℝ (T : Set E)) ∧
      (HasCenter (convexHull ℝ (T : Set E)) →
        -convexHull ℝ (T : Set E) = convexHull ℝ (T : Set E)) := by
  by_cases h : HasCenter (convexHull ℝ (S : Set E))
  · obtain ⟨v,hv⟩ := h
    let c := (1/2:ℝ) • v
    let f := AffineEquiv.constVAdd ℝ E (-c)
    let P := convexHull ℝ (S : Set E)
    have hm : Minimal (f '' P) :=
      m.image f.toAffineMap f.symm.toAffineMap (fun _ _ => f.symm_apply_apply _)
    have he : f.symm '' (f '' P) = P := by rw [image_image]; simp
    have hdim : finrank ℝ E ≤ dimK (f '' P) := by
      have hh := dimK_image_le (f '' P) f.symm.toAffineMap
      change dimK (f.symm '' (f '' P)) ≤ _ at hh
      rw [he] at hh
      exact (dimK_full hs).symm.trans_le hh
    have ht : affineSpan ℝ (f '' P) = ⊤ := by
      apply (AffineSubspace.direction_eq_top_iff_of_nonempty
        ((affineSpan_nonempty ℝ).mpr hm.nonempty)).mp
      rw [direction_affineSpan]
      exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hdim)
    have hc : c+c = v := by unfold c; rw [← add_smul]; norm_num
    have hneg (y) (hy : y ∈ f '' P) : -y ∈ f '' P := by
      obtain ⟨x,hx,rfl⟩ := hy
      refine ⟨v-x,hv x hx,?_⟩
      change -c + (v-x) = -(-c+x)
      rw [← hc]
      abel
    obtain ⟨T,hT⟩ := hm.hull
    rw [hT,affineSpan_convexHull] at ht
    refine ⟨T,ht,hT ▸ hm,fun _ => ?_⟩
    rw [← hT]
    ext y
    change -y ∈ f '' P ↔ y ∈ f '' P
    exact ⟨fun h' => by simpa using hneg _ h',hneg y⟩
  exact ⟨S,hs,m,fun h' => (h h').elim⟩

#print axioms Minimal.central_lower
#print axioms Minimal.products
#print axioms Minimal.normalize
end Winter

namespace Winter
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E}

/-- Only counterexamples with every facet a noncentral product
would need to be considered, in a Euclidean realization. -/
theorem only_products (hk : FiniteHull K) (hn : K.Nonempty) (he : ExtendsEffects K)
    (hb : ¬ HannerFace K) :
    ∃ (D : Type u) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℝ D)
      (_ : FiniteDimensional ℝ D) (T : Finset D),
      affineSpan ℝ (T : Set D) = ⊤ ∧ Minimal (convexHull ℝ (T : Set D)) ∧
      (∃ F, (polytope T).MaxFace F (vertices T)) ∧
      ∀ F, (polytope T).MaxFace F (vertices T) →
        ¬ HasCenter (convexHull ℝ (F : Set D)) ∧ ProductShape (convexHull ℝ (F : Set D)) := by
  obtain ⟨_,_,_,_,_,m,_⟩ := minimal_exists hk hn he hb
  obtain ⟨D,_,_,_,S,hs,hm⟩ := minimal_euclidean m
  obtain ⟨T,ht,hT,hc⟩ := hm.normalize hs
  exact ⟨D,_,_,inferInstance,T,ht,hT,hT.has_facet,fun _ h =>
    ⟨hT.no_central_facet h,hT.products ht hc h⟩⟩

#print axioms only_products
end Winter
