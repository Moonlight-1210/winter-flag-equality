import WinterSpecialAssembly
import WinterBadFacet

/-! Classification of minimal obstructions of cost greater than two.
The input is an arbitrary finite generating family of an actual polytope.
No two-level, center or dimension hypothesis is imposed on the construction. -/
noncomputable section
open scoped Classical
open Set
namespace Winter
open Cloud
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Finset E} {k : ℕ}

def MinimalObstruction (P : Finset E) : Prop :=
  (vertices P).Nonempty ∧ (polytope P).TwoLevel (vertices P) ∧
  ¬ HannerFace (convexHull ℝ (P : Set E)) ∧
  ∀ T, (polytope P).Ex T (vertices P) → T ⊂ vertices P →
    HannerFace (convexHull ℝ (T : Set E))

def HasFacetCost (P : Finset E) (k : ℕ) : Prop :=
  ∃ F, (polytope P).MaxFace F (vertices P) ∧
    ∀ a : ℝ, (polytope P).LiftBound (vertices P) F a ↔ (k:ℝ) ≤ a

theorem SpecialSum.all_costs (h : SpecialSum P (vertices P) k) (hk : 1 ≤ k)
    {F} (hf : (polytope P).MaxFace F (vertices P)) (a : ℝ) :
    ((polytope P).LiftBound (vertices P) F a ↔ (k:ℝ) ≤ a) ∧
    ((polytope P).SectionBound (vertices P) F a ↔ (k:ℝ) ≤ a) := by
  obtain ⟨ht,_,_,hg,hc⟩ := h.assemble .root
  have ha : (2:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast (by omega : 2 ≤ k+1)
  simpa using hg.facet_cost hc ht .root ha hf a

theorem SpecialSum.minimal (h : SpecialSum P (vertices P) k) (hk : 2 ≤ k) :
    MinimalObstruction P ∧ HasFacetCost P k := by
  obtain ⟨ht,_,_,hg,_⟩ := h.assemble .root
  obtain ⟨F,hf⟩ := facet_exists (show (polytope P).Reached (vertices P) from .root) hg.size
  have he (a) := (h.all_costs (by omega) hf a).1
  refine ⟨⟨h.1,ht,?_,h.proper⟩,F,hf,he⟩
  intro hh
  rw [← vertices_hull P] at hh
  have hn := (he 1).mp (hh.unit_cost (Finset.Subset.refl (vertices P)) hf)
  have hn' : (2:ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- All minimal obstructions admitting a single high-cost facet,
with no assumption that the facet is a simplex. -/
theorem high_cost_classification (hk : 3 ≤ k) :
    MinimalObstruction P ∧ HasFacetCost P k ↔ SpecialSum P (vertices P) k := by
  refine ⟨?_,fun h => h.minimal (by omega)⟩
  rintro ⟨⟨_,ht,_,hp⟩,F,hf,hc⟩
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hl : ¬ (polytope P).LiftBound (vertices P) F 1 := by
    intro e
    linarith [(hc 1).mp e]
  exact (firstLoss_of_bad_facet ht hp hf hl).special_sum ht hk hc

theorem high_cost_propagates (hk : 3 ≤ k) (hm : MinimalObstruction P) (h : HasFacetCost P k)
    {G} (hg : (polytope P).MaxFace G (vertices P)) (a : ℝ) :
    ((polytope P).LiftBound (vertices P) G a ↔ (k:ℝ) ≤ a) ∧
    ((polytope P).SectionBound (vertices P) G a ↔ (k:ℝ) ≤ a) :=
  ((high_cost_classification hk).mp ⟨hm,h⟩).all_costs (by omega) hg a

#print axioms SpecialSum.all_costs
#print axioms SpecialSum.minimal
#print axioms high_cost_classification
#print axioms high_cost_propagates
end Winter
