import WinterSpecialDiameter
import WinterGluedAssembly

/-! Recognition of sharp summands using only the zero pattern of the
facet rows. A common neighbor takes the place of transitive closure. -/
noncomputable section
open scoped Classical
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S B D : Finset L} {x y z : L}
  {c : StrongDual ℝ (A.Space S)}

def Compatible (A : Cloud L) (S : Finset L) (x y : L) : Prop :=
  ∀ F, A.MaxFace F S → x ∈ F ∨ y ∈ F

def CommonNeighbor (A : Cloud L) (S : Finset L) (x y : L) : Prop :=
  ∃ z ∈ S, A.Compatible S x z ∧ A.Compatible S y z

theorem Compatible.symm (h : A.Compatible S x y) : A.Compatible S y x :=
  fun F hf => (h F hf).symm

theorem Glued.cross (h : A.Glued S B D c) (hr : A.Reached S)
    (hx : x ∈ B) (hy : y ∈ D) : ¬ A.Compatible S x y := by
  obtain ⟨F,hf,hx'⟩ := avoids_vertex hr h.size (h.sub_left hx)
  obtain ⟨G,hg,hy'⟩ := avoids_vertex hr h.size (h.sub_right hy)
  let H := (B ∩ F) ∪ (D ∩ G)
  have e (i) (hi : i ∈ B) : i ∈ H ↔ i ∈ F := by
    have hn : i ∉ D := Finset.disjoint_left.mp h.disjoint hi
    simp [H,hi,hn]
  have f (i) (hi : i ∈ D) : i ∈ H ↔ i ∈ G := by
    have hn : i ∉ B := Finset.disjoint_left.mp h.disjoint.symm hi
    simp [H,hi,hn]
  have hH : A.MaxFace H S := by
    apply (h.facet_iff hr).mpr
    have em : B ∩ H = B ∩ F := by
      ext i
      by_cases hi : i ∈ B
      · simp only [Finset.mem_inter,e i hi]
      simp [hi]
    have fm : D ∩ H = D ∩ G := by
      ext i
      by_cases hi : i ∈ D
      · simp only [Finset.mem_inter,f i hi]
      simp [hi]
    rw [em,fm]
    exact ⟨Finset.union_subset (Finset.inter_subset_left.trans h.sub_left)
      (Finset.inter_subset_left.trans h.sub_right),h.facet_left hr hf,h.symm.facet_left hr hg⟩
  exact fun he => hy' ((f y hy).mp ((he H hH).resolve_left (mt (e x hx).mp hx')))

theorem Glued.neighbor_left (h : A.Glued S B D c) (hr : A.Reached S)
    (hx : x ∈ B) (hy : y ∈ S) (he : A.Compatible S x y) : y ∈ B :=
  (h.cases hy).resolve_right (fun hy' => h.cross hr hx hy' he)

theorem Glued.transfer (h : A.Glued S B D c) (hr : A.Reached S)
    (he : A.Compatible B x y) : A.Compatible S x y := by
  intro F hf
  exact (he _ (h.facet_left hr hf)).imp (fun hi => (Finset.mem_inter.mp hi).2)
    (fun hi => (Finset.mem_inter.mp hi).2)

theorem Glued.left_size (h : A.Glued S B D c) (hr : A.Reached S) : 1 < B.card := by
  obtain ⟨F,hf⟩ := facet_exists hr h.size
  have hb := h.facet_left hr hf
  exact lt_of_le_of_lt (Finset.card_pos.mpr hb.1.2.1) (Finset.card_lt_card hb.2.1)

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P X Y Z : Finset E} {d : StrongDual ℝ ((polytope P).Space X)} {r : ℝ} {i j : E}

theorem Glued.block_iff (h : (polytope P).Glued X Y Z d)
    (hr : (polytope P).Reached X) (ht : (polytope P).TwoLevel X)
    (hc : (polytope P).CommonSlackCenter X d r) (ha : 2 < r)
    (hb : HannerFace (convexHull ℝ (Y : Set E))) (hi : i ∈ Y) :
    j ∈ Y ↔ j ∈ X ∧ (polytope P).CommonNeighbor X i j := by
  constructor
  · intro hj
    have hs := h.sub_left.trans ((polytope P).inside hr)
    obtain ⟨z,hz,h1,h2⟩ := hb.shared_neighbor hs (h.center_left ht hc) (h.left_size hr) ha hi hj
    exact ⟨h.sub_left hj,z,h.sub_left hz,h.transfer hr h1,h.transfer hr h2⟩
  rintro ⟨hj,z,hz,h1,h2⟩
  exact h.neighbor_left hr (h.neighbor_left hr hi hz h1) hj h2.symm

theorem Glued.canonical (h : (polytope P).Glued X Y Z d)
    (hr : (polytope P).Reached X) (ht : (polytope P).TwoLevel X)
    (hc : (polytope P).CommonSlackCenter X d r) (ha : 2 < r)
    (hb : HannerFace (convexHull ℝ (Y : Set E))) (hi : i ∈ Y) :
    Y = X.filter (fun j => (polytope P).CommonNeighbor X i j) := by
  ext j
  rw [Finset.mem_filter]
  exact h.block_iff hr ht hc ha hb hi

end Geometry
#print axioms Glued.cross
#print axioms Glued.canonical
end Winter.Cloud
