import WinterLayers
import WinterAtoms
import WinterHannerJoin

/-! Elimination of the join-facet branch. There are no coordinate or
orientation hypotheses. Only the lower-dimensional classification on
proper faces is used. -/
noncomputable section
open scoped Classical
open Set
namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S F B : Finset E}

/-- A join facet of a sharp polytope forces Hanner-face membership or
central symmetry. The latter includes the case where the whole body
already belongs to the Hanner class. -/
theorem join_facet_step (he : ExtendsEffects (convexHull ℝ (S : Set E)))
    (h : (polytope S).MaxFace F (vertices S)) (hb : (polytope S).Detaches B F)
    (ih : ∀ G, IsExposed ℝ (convexHull ℝ (S : Set E)) G → G.Nonempty →
      G ⊂ convexHull ℝ (S : Set E) → HannerFace G) :
    HannerFace (convexHull ℝ (S : Set E)) ∨ HasCenter (convexHull ℝ (S : Set E)) := by
  have hc : (polytope S).model.Cover := (cover_iff_extendsEffects S).mpr he
  obtain ⟨I,hI,a,b,hne,P,hind⟩ := hb.partition
  rw [← vertices_hull S] at ih
  rcases P.full hne hind hc .root h with ⟨C,hc'⟩ | hl
  · left
    rw [← vertices_hull S]
    exact hc'.hannerFace_of_proper ih
  obtain ⟨s,v,hs,ht⟩ := full_layer_geometry h hl
  rcases hs with rfl|rfl
  · exact .inl (translated_prism h ht (ih _ (exposed_of_cloud_ex h.1)
      (Finset.coe_nonempty.mpr h.1.2.1).convexHull (h.1.strict_hull h.2.1.2)))
  exact .inr (reflected_center h ht)

#print axioms join_facet_step
end Winter

namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S : Finset E}

/-- In a minimal counterexample that is not centrally symmetric there
is no join facet, in any ambient finite spanning representation. -/
theorem no_join_facet (hs : affineSpan ℝ (S : Set E) = ⊤)
    (he : W (convexHull ℝ (S : Set E)) = flagCount (convexHull ℝ (S : Set E)))
    (ih : ∀ G, IsExposed ℝ (convexHull ℝ (S : Set E)) G → G.Nonempty →
      G ⊂ convexHull ℝ (S : Set E) → HannerFace G)
    (hn : ¬ HannerFace (convexHull ℝ (S : Set E)))
    (ha : ¬ HasCenter (convexHull ℝ (S : Set E)))
    {F : Finset E} (h : (polytope S).MaxFace F (vertices S)) (B : Finset E) :
    ¬ (polytope S).Detaches B F := by
  intro hb
  exact ha ((join_facet_step ((flag_equality_iff hs).mp he) h hb ih).resolve_left hn)

#print axioms no_join_facet
end Winter
