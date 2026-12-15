import WinterMinimal
import WinterCentralFacet

/-! A first unconditional reduction of the classification conjecture.
A hypothetical counterexample yields a full-dimensional minimal one.
It has no centrally symmetric facet. If it is not centrally symmetric,
then every facet is a nontrivial product of Hanner faces. -/
noncomputable section
open scoped Classical
open Set Module
namespace Winter
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S F : Finset E}

theorem Minimal.no_central_facet (m : Minimal (convexHull ℝ (S : Set E)))
    (h : (polytope S).MaxFace F (vertices S)) :
    ¬ HasCenter (convexHull ℝ (F : Set E)) := by
  rintro ⟨v,hv⟩
  let c := (1/2:ℝ) • v
  have hc : c+c = v := by
    unfold c
    rw [← add_smul]
    norm_num
  have hh : (polytope S).model.Cover := (cover_iff_extendsEffects S).mpr m.sharp
  have ih := m.proper
  rw [← vertices_hull S] at ih
  apply m.bad
  rw [← vertices_hull S]
  exact central_facet (c := c) hh .root h (fun x hx => by rw [hc]; exact hv x hx) ih

theorem Minimal.product_facet (m : Minimal (convexHull ℝ (S : Set E)))
    (hn : ¬ HasCenter (convexHull ℝ (S : Set E)))
    (h : (polytope S).MaxFace F (vertices S)) :
    ProductShape (convexHull ℝ (F : Set E)) :=
  (m.facet hn h).resolve_left (m.no_central_facet h)

theorem Minimal.alternative (m : Minimal (convexHull ℝ (S : Set E)))
    (h : (polytope S).MaxFace F (vertices S)) :
    ProductShape (convexHull ℝ (F : Set E)) ∨
    (HasCenter (convexHull ℝ (S : Set E)) ∧ ∃ B, (polytope S).Detaches B F) := by
  have hf : HannerFace (convexHull ℝ (F : Set E)) := by
    have ih := m.proper
    rw [← vertices_hull S] at ih
    exact ih _ (exposed_of_cloud_ex h.1) (Finset.coe_nonempty.mpr h.1.2.1).convexHull
      (h.1.strict_hull h.2.1.2)
  rcases hf.structure_theorem with h1|h2|h3
  · exact (m.no_central_facet h h1).elim
  · exact .inl h2
  obtain ⟨B,hb⟩ := h3.detach h.1.1
  exact .inr ⟨(join_facet_step m.sharp h hb m.proper).resolve_left m.bad,B,hb⟩

omit [FiniteDimensional ℝ E] in
theorem Minimal.has_facet (m : Minimal (convexHull ℝ (S : Set E))) :
    ∃ F, (polytope S).MaxFace F (vertices S) := by
  have hn := vertices_nonempty (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp m.nonempty))
  apply Cloud.facet_exists .root
  by_contra! h
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (le_antisymm h (Finset.card_pos.mpr hn))
  apply m.bad
  change vertices S = {x} at hx
  rw [← vertices_hull S,hx,Finset.coe_singleton,convexHull_singleton]
  exact HannerFace.singleton x

/-- An arbitrary failure of the necessary direction descends to a
full-dimensional Euclidean counterexample satisfying the alternatives. -/
theorem reduction {K : Set E} (hk : FiniteHull K) (hn : K.Nonempty)
    (he : ExtendsEffects K) (hb : ¬ HannerFace K) :
    ∃ (D : Type u) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℝ D)
      (_ : FiniteDimensional ℝ D) (T : Finset D),
      affineSpan ℝ (T : Set D) = ⊤ ∧ Minimal (convexHull ℝ (T : Set D)) ∧
      (∃ F, (polytope T).MaxFace F (vertices T)) ∧
      ∀ F, (polytope T).MaxFace F (vertices T) →
        ¬ HasCenter (convexHull ℝ (F : Set D)) ∧
        (ProductShape (convexHull ℝ (F : Set D)) ∨
         (HasCenter (convexHull ℝ (T : Set D)) ∧ ∃ B, (polytope T).Detaches B F)) := by
  obtain ⟨_,_,_,_,_,m,_⟩ := minimal_exists hk hn he hb
  obtain ⟨D,_,_,_,T,ht,hm⟩ := minimal_euclidean m
  exact ⟨D,_,_,inferInstance,T,ht,hm,hm.has_facet,fun _ h =>
    ⟨hm.no_central_facet h,hm.alternative h⟩⟩

#print axioms Minimal.no_central_facet
#print axioms Minimal.product_facet
#print axioms reduction
end Winter
