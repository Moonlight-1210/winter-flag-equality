import WinterFaces
import WinterJoin

/-! Hereditary two-levelness and the lifting of individual facet rows.
No bounded extension hypothesis is used to lift these special effects. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F B : Finset L}

/-- Every facet can be cut out by a normalized binary slack. -/
def TwoLevel (A : Cloud L) (S : Finset L) : Prop :=
  ∀ ⦃F⦄, A.MaxFace F S → ∃ u ∈ A.V, (∀ x ∈ F, u x = 0) ∧ ∀ x ∈ S, x ∉ F → u x = 1

/-- A facet that contains the specified exposed face and avoids one
specified exterior vertex. Pinning an additional zero preserves avoidance. -/
theorem Ex.over_avoiding {B : Finset L} (h : A.Ex B S) {x : L} (hx : x ∈ S) (hn : x ∉ B) :
    ∃ G, A.MaxFace G S ∧ B ⊆ G ∧ x ∉ G := by
  obtain ⟨F,hf,hbf⟩ := A.over h ⟨h.1,fun hh => hn (hh hx)⟩
  by_cases hm : x ∈ F
  · obtain ⟨hb,⟨i,hi⟩,u,hu,h0,hp⟩ := h
    obtain ⟨c,hc,k,hk,hkn,he⟩ := A.reduce hf u
    let v := u - c • A.slack F S
    have hv := A.V.sub_mem hu (A.V.smul_mem c (A.sl hf).1)
    have eq (j) (hj : j ∈ F) : v j = u j := by simp [v,(A.sl hf).2.1 j hj]
    have hz (j) (hj : j ∈ B) := (eq j (hbf hj)).trans (h0 j hj)
    have pos (j) (hj : j ∈ S) : 0 ≤ v j := by
      by_cases h' : j ∈ F
      · rw [eq j h']
        exact if h'' : j ∈ B then (h0 j h'').ge else (hp j hj h'').le
      exact hc j hj h'
    let C := S.filter fun j => v j = 0
    have hex : A.Ex C S := A.zeros hv pos (hb hi) (hz i hi)
    have hnc : x ∉ C := fun hx' =>
      (hp x hx hn).ne' ((eq x hm).symm.trans (Finset.mem_filter.mp hx').2)
    have hbc : B ⊂ C :=
      ⟨fun _ hj => Finset.mem_filter.mpr ⟨hb hj,hz _ hj⟩,
        fun h' => hkn (hbf (h' (Finset.mem_filter.mpr ⟨hk,he⟩)))⟩
    obtain ⟨G,hg,hcg,hh⟩ := Ex.over_avoiding hex hx hnc
    exact ⟨G,hg,Finset.Subset.trans hbc.1 hcg,hh⟩
  exact ⟨F,hf,hbf,hm⟩
termination_by S.card - B.card
decreasing_by
  change S.card - C.card < S.card - B.card
  have hlt := Finset.card_lt_card hbc
  have := Finset.card_le_card hex.1
  omega

/-- Every facet of a face is the trace of an ambient facet. -/
theorem Ex.lift_facet (hf : A.Ex F S) (hb : A.MaxFace B F) :
    ∃ G, A.MaxFace G S ∧ ∀ x ∈ F, x ∈ G ↔ x ∈ B := by
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hb.2.1.2
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨G,hg,hbg,hxg⟩ := (hb.1.trans hf).over_avoiding (hf.1 hx) hn
  let C := F ∩ G
  have hbc : B ⊆ C := fun _ hi => Finset.mem_inter.mpr ⟨hb.1.1 hi,hbg hi⟩
  have hc : A.Ex C F := by
    obtain ⟨i,hi⟩ := hb.1.2.1
    obtain ⟨u,hu,h0,hp⟩ := hg.1.2.2
    exact ⟨Finset.inter_subset_left,⟨i,hbc hi⟩,u,hu,
      fun j hj => h0 j (Finset.mem_inter.mp hj).2,
      fun j hj hn' => hp j (hf.1 hj) fun h' => hn' (Finset.mem_inter.mpr ⟨hj,h'⟩)⟩
  have hcb := hb.2.2 C hc hbc ⟨hc.1,fun h' => hxg (Finset.mem_inter.mp (h' hx)).2⟩
  exact ⟨G,hg,fun _ hi => ⟨fun h' => hcb (Finset.mem_inter.mpr ⟨hi,h'⟩),fun h' => hbg h'⟩⟩

/-- Lifts a specified normalized row, retaining binarity everywhere. -/
theorem TwoLevel.lift (ht : A.TwoLevel S) (hf : A.Ex F S) (hb : A.MaxFace B F) :
    ∃ u ∈ A.V, (∀ x ∈ B, u x = 0) ∧ (∀ x ∈ F, x ∉ B → u x = 1) ∧
      ∀ x ∈ S, u x = 0 ∨ u x = 1 := by
  obtain ⟨G,hg,he⟩ := hf.lift_facet hb
  obtain ⟨u,hu,h0,h1⟩ := ht hg
  refine ⟨u,hu,fun x hx => h0 x ((he x (hb.1.1 hx)).mpr hx),
    fun x hx hn => h1 x (hf.1 hx) (mt (he x hx).mp hn),?_⟩
  exact fun x hx => if h : x ∈ G then Or.inl (h0 x h) else Or.inr (h1 x hx h)

theorem TwoLevel.face (ht : A.TwoLevel S) (hf : A.Ex F S) : A.TwoLevel F := by
  intro B hb
  obtain ⟨u,hu,h0,h1,_⟩ := ht.lift hf hb
  exact ⟨u,hu,h0,h1⟩

#print axioms Ex.over_avoiding
#print axioms Ex.lift_facet
#print axioms TwoLevel.lift
#print axioms TwoLevel.face
end Winter.Cloud
