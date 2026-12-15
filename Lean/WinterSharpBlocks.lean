import WinterGoodTrace

/-! Every summand reconstructed from a single distance class is
a Hanner face with a special simplex at the gluing point. -/
noncomputable section
open scoped Classical
open AffineExtension Set
namespace Winter
open Cloud
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P S F B D : Finset E} {c : StrongDual ℝ ((polytope P).Space S)} {x : E} {r : ℝ}

omit [FiniteDimensional ℝ E] in
theorem Cloud.CommonSlackCenter.special_subset
    (hc : (polytope P).CommonSlackCenter S c r)
    (ht : (polytope P).TwoLevel S) (hs : S ⊆ vertices P) (hn : 1 < S.card) :
    ∃ T, (polytope P).SpecialSimplex S T ∧ r = (T.card : ℝ) ∧
      r • c = ∑ i ∈ T, (polytope P).ev S i := by
  have h : (polytope S).CommonSlackCenter S c r := ⟨hc.one,hc.positive,hc.normalized⟩
  have hr : (polytope S).Reached S := by
    have h' : (polytope S).Reached (vertices S) := .root
    rwa [true_subset (P := P) hs] at h'
  obtain ⟨T,hT,e,he⟩ := h.special ht hr hn
  exact ⟨T,⟨hT.subset,hT.meets⟩,e,he⟩

theorem Cloud.FirstLoss.sharp_block (h : (polytope P).FirstLoss S F)
    (ht : (polytope P).TwoLevel (vertices P)) (hl : ¬ (polytope P).LiftBound S F 2)
    (hg : (polytope P).Glued S B D c)
    (he : B \ F = (polytope P).Cluster S F x)
    (hc : (polytope P).CommonSlackCenter S c r) :
    HannerFace (convexHull ℝ (B : Set E)) ∧
      ∃ T, (polytope P).SpecialSimplex B T ∧ r = (T.card : ℝ) ∧
        r • hg.leftCenter = ∑ i ∈ T, (polytope P).ev B i := by
  let A := polytope P
  have hf := h.pair.1
  have hts := ht.face h.face
  have hr := reached_of_ex .root h.face
  have ha : 3 < r := by
    by_contra! ha
    apply hl
    exact ((h.center_cost ht hc).2 2).1.mpr (by linarith)
  have hfb := hg.facet_left hr hf
  have hb := hg.sub_left.trans h.face.1
  have htb := hg.two_left hts
  have hcb := hg.center_left hts hc
  have hsize : 1 < B.card := by
    have hh := Finset.card_lt_card hfb.2.1
    have hh' := Finset.card_pos.mpr hfb.1.2.1
    omega
  refine ⟨sharp_of_one_good_facet hb htb hcb ha ?_ hfb ?_,
    hcb.special_subset htb hb hsize⟩
  · intro T hT hsub
    exact h.proper_hanner ht (hg.proper_left hT hsub)
      ⟨hT.1.trans hg.sub_left,fun e => hsub.2 (hg.sub_left.trans e)⟩
  apply hg.trace_good hts hr hf
  intro a ha' b hb'
  rw [he] at ha' hb'
  obtain ⟨ha',ea⟩ := Finset.mem_filter.mp ha'
  obtain ⟨hb',eb⟩ := Finset.mem_filter.mp hb'
  exact h.transitive (h.binary_base ht) ht hl ha' hb'
    ((norm_sub_rev (A.probe F a) (A.probe F x)).le.trans ea) eb

theorem Cloud.FirstLoss.cluster_block (h : (polytope P).FirstLoss S F)
    (ht : (polytope P).TwoLevel (vertices P)) (hl : ¬ (polytope P).LiftBound S F 2)
    (hx : x ∈ S \ F) :
    ∃ B c, ∃ hg : (polytope P).Glued S B (S \ B) c,
      B \ F = (polytope P).Cluster S F x ∧ HannerFace (convexHull ℝ (B : Set E)) ∧
      ∃ T, (polytope P).SpecialSimplex B T ∧
        (T.card : ℝ) • hg.leftCenter = ∑ i ∈ T, (polytope P).ev B i ∧
        (polytope P).CommonSlackCenter S c (T.card : ℝ) := by
  have hq := h.ridge_cut ht hl hx
  have hts := ht.face h.face
  have hr := reached_of_ex .root h.face
  obtain ⟨c,hg⟩ := hq.glued hts hr h.pair.1
  have he : (polytope P).Side S F ((polytope P).Cluster S F x) \ F =
      (polytope P).Cluster S F x := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi,hif⟩ := Finset.mem_sdiff.mp hi
      exact (Finset.mem_union.mp hi).resolve_left (fun e => hif (Finset.mem_filter.mp e).1)
    exact fun hi => Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hi,
      (Finset.mem_sdiff.mp (hq.proper.1 hi)).2⟩
  obtain ⟨r,_,hc⟩ := hg.common_center hts hr
  obtain ⟨hh,T,hT,e,he'⟩ := h.sharp_block ht hl hg he hc
  exact ⟨_,c,hg,he,hh,T,hT,e ▸ he',e ▸ hc⟩

#print axioms Cloud.FirstLoss.sharp_block
#print axioms Cloud.FirstLoss.cluster_block
end Winter
