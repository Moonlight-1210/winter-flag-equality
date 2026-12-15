import WinterTopJoin

/-! Geometry of a first obstruction of extension cost greater than two. -/
noncomputable section
open scoped Classical
open AffineExtension Set
namespace Winter
open Cloud
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P S F : Finset E}

theorem Cloud.FirstLoss.both_joins (h : (polytope P).FirstLoss S F)
    (ht : (polytope P).TwoLevel (vertices P)) (hl : ¬ (polytope P).LiftBound S F 2) :
    JoinShape (convexHull ℝ (F : Set E)) ∧ JoinShape (convexHull ℝ (↑(S \ F) : Set E)) := by
  let A := polytope P
  have hf := h.pair.1
  have hs : F ⊆ vertices P := hf.1.1.trans h.face.1
  have hc (u) (hu : u ∈ A.V) (he : Effect F u) :
      u ∈ convexHull ℝ {v | v ∈ A.V ∧ ∀ z ∈ F, v z = 0 ∨ v z = 1} := by
    have hh := h.proper_hanner ht hf.1 hf.2.1
    have e := true_subset (P := P) hs
    have he' : Effect (vertices F) u := by rwa [e]
    have hm := hh.effect_mem_convexHull_binary hu he'
    rwa [e] at hm
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hf.2.1.2
  let B := A.Cluster S F x
  have hd : A.Detaches B (S \ F) := h.top_join hc ht hl hx
  have hex : A.Ex (S \ F) S := by
    obtain ⟨r,hr,h0,h1⟩ := (ht.face h.face) hf
    refine ⟨Finset.sdiff_subset,⟨x,hx⟩,1-r,A.V.sub_mem A.unit hr,?_,?_⟩
    · intro i hi
      obtain ⟨hi,hi'⟩ := Finset.mem_sdiff.mp hi
      simp [h1 i hi hi']
    intro i hi hn
    have hh : i ∈ F := by_contra fun hh => hn (Finset.mem_sdiff.mpr ⟨hi,hh⟩)
    simp [h0 i hh]
  have face {T : Finset E} (he : A.Ex T (S \ F)) :
      HannerFace (convexHull ℝ (T : Set E)) := by
    obtain ⟨i,hi⟩ := hf.1.2.1
    exact h.proper_hanner ht (he.trans hex) ⟨he.1.trans hex.1,fun hn =>
      (Finset.mem_sdiff.mp (he.1 (hn (hf.1.1 hi)))).2 hi⟩
  obtain ⟨ha,hb⟩ := hd.faces
  refine ⟨h.join ht,_,_,face ha,face hb,hd.joinSplit,?_⟩
  rw [convexHull_convexHull_union_left,convexHull_convexHull_union_right,
    Finset.coe_sdiff (S \ F) B,
    union_sdiff_cancel (Finset.coe_subset.mpr hd.2.1.1)]

#print axioms Cloud.FirstLoss.both_joins
end Winter
