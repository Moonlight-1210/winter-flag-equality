import WinterSharpBlocks

/-! A partition into Hanner summands determined intrinsically by
the distance classes of any high-cost base facet. -/
noncomputable section
open scoped Classical
open AffineExtension Set
namespace Winter
open Cloud
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P S F : Finset E} {x y z : E}

def Cloud.Parts {L : Type*} (A : Cloud L) (S F : Finset L) :=
  (S \ F).image fun x => A.Side S F (A.Cluster S F x)

theorem Cloud.FirstLoss.cluster_eq (h : (polytope P).FirstLoss S F)
    (ht : (polytope P).TwoLevel (vertices P)) (hl : ¬ (polytope P).LiftBound S F 2)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F) (hz : z ∈ (polytope P).Cluster S F x)
    (hz' : z ∈ (polytope P).Cluster S F y) :
    (polytope P).Cluster S F x = (polytope P).Cluster S F y := by
  let A := polytope P
  have xy := h.transitive (h.binary_base ht) ht hl hx hy (Finset.mem_filter.mp hz).2
    ((norm_sub_rev (A.probe F z) (A.probe F y)).le.trans (Finset.mem_filter.mp hz').2)
  have yx := (norm_sub_rev (A.probe F y) (A.probe F x)).le.trans xy
  ext i
  simp only [Cluster,Finset.mem_filter]
  exact ⟨fun e => ⟨e.1,h.transitive (h.binary_base ht) ht hl hy e.1 yx e.2⟩,fun e => ⟨e.1,h.transitive (h.binary_base ht) ht hl hx e.1 xy e.2⟩⟩

theorem Cloud.FirstLoss.label (h : (polytope P).FirstLoss S F)
    (ht : (polytope P).TwoLevel (vertices P)) (hl : ¬ (polytope P).LiftBound S F 2)
    {i} (hi : i ∈ S) :
    ∃ z ∈ S \ F, ∀ y ∈ S \ F,
      i ∈ (polytope P).Side S F ((polytope P).Cluster S F y) ↔
      z ∈ (polytope P).Cluster S F y := by
  have hf := h.pair.1
  have hts := ht.face h.face
  by_cases hif : i ∈ F
  · obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hf.2.1.2
    have hr := reached_of_ex .root h.face
    have hn := (h.ridge_cut ht hl hx).large hts hr hf
    obtain ⟨R,hR,hir⟩ := avoids_vertex (.step hr hf) hn hif
    obtain ⟨r,w⟩ := hts.wall hf hR
    obtain ⟨z,hz,h0⟩ := w.hits
    refine ⟨z,hz,fun y hy => ?_⟩
    have hc := h.ridge_cut ht hl hy
    have hs := hc.respects hts hf
    have hi' : i ∉ (polytope P).Cluster S F y :=
      fun e => (Finset.mem_sdiff.mp (hc.proper.1 e)).2 hif
    simp only [Side,Finset.mem_union,hi',or_false,hs.support hts hf w hif hir]
    constructor
    · rintro ⟨a,ha,hac,e⟩
      exact hs r w.coord w.row a ha z hz e h0 hac
    exact fun e => ⟨z,hz,e,h0⟩
  refine ⟨i,Finset.mem_sdiff.mpr ⟨hi,hif⟩,fun y _ => ?_⟩
  simp [Side,Bottom,hif]

theorem Cloud.FirstLoss.partition (h : (polytope P).FirstLoss S F)
    (ht : (polytope P).TwoLevel (vertices P)) (hl : ¬ (polytope P).LiftBound S F 2)
    (i) (hi : i ∈ S) :
    ∃! B, B ∈ (polytope P).Parts S F ∧ i ∈ B := by
  obtain ⟨x,hx,e⟩ := h.label ht hl hi
  have hh : x ∈ (polytope P).Cluster S F x := by
    refine Finset.mem_filter.mpr ⟨hx,?_⟩
    have ee : (polytope P).probe F x - (polytope P).probe F x = 0 :=
      sub_self ((polytope P).probe F x)
    rw [ee]
    exact ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) (fun v _ => by simp)
  refine ⟨_,⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,(e _ hx).mpr hh⟩,?_⟩
  rintro B ⟨hB,hiB⟩
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hB
  rw [h.cluster_eq ht hl hy hx ((e y hy).mp hiB) hh]

#print axioms Cloud.FirstLoss.cluster_eq
#print axioms Cloud.FirstLoss.partition
end Winter
