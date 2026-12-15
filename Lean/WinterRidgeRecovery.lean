import WinterRidgeCriterion

/-! Recovery of the entire bipartition and of the gluing point.
Disconnectedness at one facet implies the same at every facet. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S B D B' D' C F T : Finset L}
  {c c' : StrongDual ℝ (A.Space S)} {r : Func L} {i z : L}

theorem Glued.same_side (h : A.Glued S B D c) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (w : A.Wall S F T r) (hi : i ∈ F) (hib : i ∈ B) (hit : i ∉ T)
    (hz : z ∈ S \ F) (hz0 : r z = 0) : z ∈ B := by
  obtain ⟨G,hg,eg,ew⟩ := w.ambient ht hf
  obtain ⟨J,hj,hb,hd⟩ := h.mixed_facet ht hf hg
  have hij := hb i hib hi
  have hig : i ∉ G := mt (eg i hi).mp hit
  obtain ⟨hz,hzf⟩ := Finset.mem_sdiff.mp hz
  have hzg := (ew _ hz).mp hz0
  by_contra hzb
  have hzd := (h.cases hz).resolve_left hzb
  have hsub : G ⊆ J := by
    intro x hx
    rcases h.cases (hg.1.1 hx) with hxb|hxd
    · by_cases hxf : x ∈ F
      · exact hb x hxb hxf
      exact False.elim (h.ridge_separated hf (Finset.mem_sdiff.mpr ⟨hxb,hxf⟩)
        (Finset.mem_sdiff.mpr ⟨hzd,hzf⟩) w.facet hg eg hx hzg)
    exact hd x hxd hx
  exact hig (hg.2.2 _ hj.1 hsub hj.2.1 hij)

theorem Glued.recover (h : A.Glued S B D c) (ht : A.TwoLevel S) (hr : A.Reached S)
    (hf : A.MaxFace F S) : A.Side S F (B \ F) = B := by
  ext i
  constructor
  · intro hi
    rcases Finset.mem_union.mp hi with hb|hb
    · obtain ⟨hi,T,r,w,hit,z,hz,hzb,h0⟩ := Finset.mem_filter.mp hb
      apply (h.cases (hf.1.1 hi)).resolve_right
      intro hid
      exact Finset.disjoint_left.mp h.disjoint (Finset.mem_sdiff.mp hzb).1
        (h.symm.same_side ht hf w hi hid hit hz h0)
    exact (Finset.mem_sdiff.mp hb).1
  intro hib
  by_cases hi : i ∈ F
  · obtain ⟨T,hT,hit⟩ := avoids_vertex (.step hr hf) ((h.ridgeCut hf).large ht hr hf) hi
    obtain ⟨r,w⟩ := ht.wall hf hT
    obtain ⟨z,hz,h0⟩ := w.hits
    have hzb := h.same_side ht hf w hi hib hit hz h0
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,T,r,w,hit,z,hz,
      Finset.mem_sdiff.mpr ⟨hzb,(Finset.mem_sdiff.mp hz).2⟩,h0⟩)
  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hib,hi⟩)

theorem Glued.unique_of_trace (h : A.Glued S B D c) (h' : A.Glued S B' D' c')
    (ht : A.TwoLevel S) (hr : A.Reached S) (hf : A.MaxFace F S)
    (he : B \ F = B' \ F) : B = B' ∧ D = D' ∧ c = c' := by
  have hb : B = B' := by rw [← h.recover ht hr hf,he,h'.recover ht hr hf]
  obtain ⟨_,_,hc⟩ := h.common_center ht hr
  obtain ⟨_,_,hc'⟩ := h'.common_center ht hr
  refine ⟨hb,?_,(hc.unique hc' ht hr h.size).2⟩
  subst B'
  ext i
  exact ⟨fun hi => (h'.cases (h.sub_right hi)).resolve_left
    (fun e => Finset.disjoint_left.mp h.disjoint e hi),
    fun hi => (h.cases (h'.sub_right hi)).resolve_left
    (fun e => Finset.disjoint_left.mp h'.disjoint e hi)⟩

theorem RidgeCut.uniform (h : A.RidgeCut S F C) (ht : A.TwoLevel S)
    (hr : A.Reached S) (hf : A.MaxFace F S) :
    ∃ T, A.SpecialSimplex S T ∧ 2 ≤ T.card ∧
      ∀ G, A.MaxFace G S → (∃ U, A.RidgeCut S G U) ∧
        ∀ a : ℝ, (A.LiftBound S G a ↔ (T.card : ℝ) - 1 ≤ a) ∧
          (A.SectionBound S G a ↔ (T.card : ℝ) - 1 ≤ a) := by
  obtain ⟨c,hg⟩ := h.glued ht hr hf
  obtain ⟨r,ha,hc⟩ := hg.common_center ht hr
  obtain ⟨T,hT,e,_⟩ := hc.special ht hr hg.size
  refine ⟨T,hT,hT.two_le hr hg.size,fun G hG => ⟨⟨_,hg.ridgeCut hG⟩,fun a => ?_⟩⟩
  rw [← e]
  exact hg.facet_cost hc ht hr ha hG a

#print axioms Glued.recover
#print axioms Glued.unique_of_trace
#print axioms RidgeCut.uniform
end Winter.Cloud
