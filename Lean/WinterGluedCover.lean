import WinterGluedProper

/-! A cover by Hanner summands suffices. The blocks in the hypothesis
need not form a partition. -/
noncomputable section
open scoped Classical
namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P S : Finset E}

theorem hanner_proper_of_glued_cover
    (h : ∀ i ∈ S, ∃ B c, i ∈ B ∧ (polytope P).Glued S B (S \ B) c ∧
      HannerFace (convexHull ℝ (B : Set E))) :
    ∀ G, (polytope P).Ex G S → G ⊂ S → HannerFace (convexHull ℝ (G : Set E)) := by
  intro G
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    intro he hp
    obtain ⟨i,hi⟩ := he.2.1
    obtain ⟨B,c,hb,hg,hh⟩ := h i (he.1 hi)
    have hn : (B ∩ G).Nonempty := ⟨i,Finset.mem_inter.mpr ⟨hb,hi⟩⟩
    have hf : HannerFace (convexHull ℝ (↑(B ∩ G) : Set E)) :=
      (extension_iff_hannerFace ⟨B ∩ G,rfl⟩ (Finset.coe_nonempty.mpr hn).convexHull).mp
        (hh.extendsEffects.on_face ⟨B,rfl⟩ (exposed_of_cloud_ex (hg.trace_ex he hn)))
    by_cases hd : ((S \ B) ∩ G).Nonempty
    · have hj := hg.detaches he hp hn hd
      apply hj.hannerFace hf
      have hs : G \ (B ∩ G) ⊂ G := ⟨Finset.sdiff_subset,
        fun e => (Finset.mem_sdiff.mp (e hi)).2 (Finset.mem_inter.mpr ⟨hb,hi⟩)⟩
      exact ih _ hs (hj.faces.2.trans he) ⟨hs.1.trans he.1,fun e => hp.2 (e.trans hs.1)⟩
    have eq : B ∩ G = G := Finset.Subset.antisymm Finset.inter_subset_right fun j hj =>
      Finset.mem_inter.mpr ⟨(hg.cases (he.1 hj)).resolve_right
        (fun hk => hd ⟨j,Finset.mem_inter.mpr ⟨hk,hj⟩⟩),hj⟩
    rwa [eq] at hf

#print axioms hanner_proper_of_glued_cover
end Winter
