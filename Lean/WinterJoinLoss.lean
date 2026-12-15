import WinterMinimalLoss

/-! Testing covers with a join of Hanner faces on the lower side suffices.
The lower side cannot be centrally symmetric or a nontrivial product. -/
noncomputable section
open scoped Classical
open Set
namespace Winter

theorem Cloud.FirstLoss.forbidden {L : Type*} {A : Cloud L} {S F : Finset L}
    (h : A.FirstLoss S F) : A.Forbidden := by
  obtain ⟨hf,x,hx,y,hy,r,s,hr,hs',he⟩ := h.pair
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  exact ⟨S,F,x,y,r,s,h.face,hf,hx,hxf,hy,hyf,hr,hs',he⟩

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Finset E}

/-- In particular the test on a join cannot be replaced by a test on
a product or a centrally symmetric facet. -/
def JoinLoss (P : Finset E) : Prop :=
  ∃ S F, (polytope P).Ex S (vertices P) ∧ (polytope P).Blocked S F ∧
    HannerFace (convexHull ℝ (F : Set E)) ∧ JoinShape (convexHull ℝ (F : Set E)) ∧
    ¬ HasCenter (convexHull ℝ (F : Set E)) ∧ ¬ ProductShape (convexHull ℝ (F : Set E)) ∧
    ∀ G, (polytope P).Ex G S → G ⊂ S → HannerFace (convexHull ℝ (G : Set E))

theorem joinLoss_iff (ht : (polytope P).TwoLevel (vertices P)) :
    JoinLoss P ↔ (polytope P).Forbidden := by
  constructor
  · rintro ⟨S,F,hq,⟨hf,x,hx,y,hy,r,s,hr,hs,he⟩,_⟩
    obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
    exact ⟨S,F,x,y,r,s,hq,hf,hx,hxf,hy,hyf,hr,hs,he⟩
  intro hb
  obtain ⟨S,F,h⟩ := hb.first
  have hf := h.pair.1
  have hsub : F ⊆ vertices P := hf.1.1.trans h.face.1
  refine ⟨S,F,h.face,h.pair,h.proper_hanner ht hf.1 hf.2.1,h.join ht,?_,?_,
    fun _ => h.proper_hanner ht⟩
  · rintro ⟨c,hc⟩
    have hs := reflection_of_central (c := (1/2:ℝ) • c) hsub (by
      intro x hx
      rw [← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]
      exact hc x hx)
    exact h.pair.no_center (ht.face h.face) h.face.1 hs
  intro hp
  obtain ⟨_,_,p,hn,hm⟩ := hp.partners hsub
  exact hn (h.no_product ht p hm)

theorem hannerFace_iff_join_test (hn : P.Nonempty) :
    HannerFace (convexHull ℝ (P : Set E)) ↔
      (polytope P).TwoLevel (vertices P) ∧ ¬ JoinLoss P := by
  rw [hannerFace_iff_rows hn]
  exact ⟨fun h => ⟨h.1,mt (joinLoss_iff h.1).mp h.2⟩,
    fun h => ⟨h.1,mt (joinLoss_iff h.1).mpr h.2⟩⟩

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Finset E}

theorem flag_equality_iff_join_test (hs : affineSpan ℝ (P : Set E) = ⊤) :
    W (convexHull ℝ (P : Set E)) = allFlagCount (convexHull ℝ (P : Set E)) ↔
      (polytope P).TwoLevel (vertices P) ∧ ¬ JoinLoss P := by
  rw [flag_equality_iff_rows hs]
  exact ⟨fun h => ⟨h.1,mt (joinLoss_iff h.1).mp h.2⟩,
    fun h => ⟨h.1,mt (joinLoss_iff h.1).mpr h.2⟩⟩

end

#print axioms joinLoss_iff
#print axioms hannerFace_iff_join_test
#print axioms flag_equality_iff_join_test
end Winter
