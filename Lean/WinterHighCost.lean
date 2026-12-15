import WinterRidgeRecovery

/-! On actual finite hulls a single first failure above two forces
one and the same integer extension cost at every facet. -/
noncomputable section
open scoped Classical
open AffineExtension Set
namespace Winter
open Cloud
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P S F : Finset E} {x : E}

theorem Cloud.FirstLoss.binary_base (h : (polytope P).FirstLoss S F)
    (ht : (polytope P).TwoLevel (vertices P)) (u) (hu : u ∈ (polytope P).V)
    (he : Effect F u) :
    u ∈ convexHull ℝ {v | v ∈ (polytope P).V ∧ ∀ z ∈ F, v z = 0 ∨ v z = 1} := by
  have hf := h.pair.1
  have hs : F ⊆ vertices P := hf.1.1.trans h.face.1
  have hh := h.proper_hanner ht hf.1 hf.2.1
  have e := true_subset (P := P) hs
  have he' : Effect (vertices F) u := by rwa [e]
  have hm := hh.effect_mem_convexHull_binary hu he'
  rwa [e] at hm

theorem Cloud.FirstLoss.ridge_cut (h : (polytope P).FirstLoss S F)
    (ht : (polytope P).TwoLevel (vertices P))
    (hl : ¬ (polytope P).LiftBound S F 2) (hx : x ∈ S \ F) :
    (polytope P).RidgeCut S F ((polytope P).Cluster S F x) := by
  have hc := h.binary_base ht
  have hd := h.top_join hc ht hl hx
  exact (h.cluster_respects hc ht hl hx).ridgeCut (ht.face h.face) h.pair.1 hd.1 hd.2.1

theorem Cloud.FirstLoss.high_cost (h : (polytope P).FirstLoss S F)
    (ht : (polytope P).TwoLevel (vertices P))
    (hl : ¬ (polytope P).LiftBound S F 2) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ ((polytope P).rankV S - 1) / 2 ∧
      (∃ T, (polytope P).SpecialSimplex S T ∧ T.card = k+1) ∧
      ∀ G, (polytope P).MaxFace G S → (∃ C, (polytope P).RidgeCut S G C) ∧
        ∀ a : ℝ, ((polytope P).LiftBound S G a ↔ (k : ℝ) ≤ a) ∧
          ((polytope P).SectionBound S G a ↔ (k : ℝ) ≤ a) := by
  have hf := h.pair.1
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hf.2.1.2
  obtain ⟨T,hT,_,hc⟩ := (h.ridge_cut ht hl hx).uniform (ht.face h.face)
    (reached_of_ex .root h.face) hf
  obtain ⟨k,_,hu,he⟩ := h.integer_cost ht
  have hk : (2 : ℝ) < k := lt_of_not_ge (fun e => hl ((he _).1.mpr e))
  have eq : (T.card : ℝ) - 1 = k := le_antisymm
    (((hc F hf).2 _).1.mp ((he _).1.mpr le_rfl))
    ((he _).1.mp (((hc F hf).2 _).1.mpr le_rfl))
  have eq' : T.card = k+1 := by
    have e : (T.card : ℝ) = k+1 := by linarith
    exact_mod_cast e
  refine ⟨k,by exact_mod_cast hk,hu,⟨T,hT,eq'⟩,fun G hG => ?_⟩
  simpa only [eq] using hc G hG

#print axioms Cloud.FirstLoss.ridge_cut
#print axioms Cloud.FirstLoss.high_cost
end Winter
