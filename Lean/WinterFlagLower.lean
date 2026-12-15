import WinterTwoLevel
import WinterContent

/-!
Incidence and flag counts for arbitrary finite configurations. Intersecting
facets with a fixed facet realizes each of its facets. Keeping only facets
through a prescribed face gives the codimension lower bound in the interval
above that face.
-/
noncomputable section
open scoped Classical

namespace Winter.Cloud

variable {L : Type*} {A : Cloud L} {S Q : Finset L}

theorem Ex.facets_above {S : Finset L} (h : A.Ex Q S) :
    A.rankV S - A.rankV Q ≤ ((A.facets S).filter fun F => Q ⊆ F).card := by
  by_cases he : S ⊆ Q
  · rw [Finset.Subset.antisymm he h.1,Nat.sub_self]
    exact Nat.zero_le _
  obtain ⟨J,hj,hq⟩ := A.over h ⟨h.1,he⟩
  let B := (A.facets S).filter fun F => Q ⊆ F
  let C := (A.facets J).filter fun F => Q ⊆ F
  have hJ : J ∈ B := Finset.mem_filter.mpr ⟨mem_facets.mpr hj,hq⟩
  have hle : C.card ≤ (B.erase J).card := by
    apply Finset.card_le_card_of_surjOn (fun F => J ∩ F)
    intro G hG
    obtain ⟨hG,hqg⟩ := Finset.mem_filter.mp hG
    have hg := mem_facets.mp hG
    obtain ⟨F,hf,heq⟩ := hj.1.lift_facet hg
    have hgf : G ⊆ F := fun z hz => (heq z (hg.1.1 hz)).mpr hz
    have hne : F ≠ J := fun e =>
      hg.2.1.2 (fun z hz => (heq z hz).mp (by rw [e]; exact hz))
    refine ⟨F,Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr
      ⟨mem_facets.mpr hf,Finset.Subset.trans hqg hgf⟩⟩,?_⟩
    exact Finset.Subset.antisymm
      (fun z hz => (heq z (Finset.mem_inter.mp hz).1).mp (Finset.mem_inter.mp hz).2)
      (fun z hz => Finset.mem_inter.mpr ⟨hg.1.1 hz,hgf hz⟩)
  have h' : A.Ex Q J := by
    obtain ⟨_,hn,u,hu,h0,h1⟩ := h
    exact ⟨hq,hn,u,hu,h0,fun z hz => h1 z (hj.1.1 hz)⟩
  have ih : A.rankV J - A.rankV Q ≤ C.card := Ex.facets_above h'
  change _ ≤ B.card
  rw [rank_facet hj, ← Finset.card_erase_add_one hJ]
  omega
termination_by S.card
decreasing_by exact Finset.card_lt_card hj.2.1

private theorem singleton_face (hr : A.Reached S) {x : L} (hx : x ∈ S) :
    A.Ex {x} S := by
  obtain ⟨u,hu,h0,hp⟩ := A.exposed x (A.inside hr hx)
  exact ⟨Finset.singleton_subset_iff.mpr hx,Finset.singleton_nonempty x,u,hu,
    fun z hz => by rwa [Finset.mem_singleton.mp hz],
    fun z hz hn => hp z (A.inside hr hz) (mt Finset.mem_singleton.mpr hn)⟩

theorem rank_le_facets_card (hr : A.Reached S) (hs : 1 < S.card) :
    A.rankV S ≤ (A.facets S).card := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hs
  obtain ⟨F,hf,_,hn⟩ := (singleton_face hr hy).over_avoiding hx (by simpa using hxy)
  have he := (singleton_face hr hx).facets_above
  rw [A.rank_point (Finset.card_singleton x)] at he
  have hlt : ((A.facets S).filter fun J => {x} ⊆ J).card < (A.facets S).card := by
    refine Finset.card_lt_card ⟨Finset.filter_subset _ _,fun h => hn ?_⟩
    exact (Finset.mem_filter.mp (h (mem_facets.mpr hf))).2 (Finset.mem_singleton_self _)
  omega

theorem flags_lower {S : Finset L} (hr : A.Reached S) (hn : S.Nonempty) :
    (A.rankV S).factorial ≤ A.flags S := by
  by_cases h : S.card ≤ 1
  · have h0 := Finset.card_pos.mpr hn
    rw [flags,if_pos h,A.rank_point (show S.card = 1 by omega)]
    exact le_rfl
  have hs := lt_of_not_ge h
  have hm := A.rank_pos hn
  have hf : (A.rankV S).factorial = A.rankV S * (A.rankV S - 1).factorial := by
    simpa only [Nat.sub_add_cancel hm] using Nat.factorial_succ (A.rankV S - 1)
  rw [flags,if_neg h,Finset.sum_attach (A.facets S) A.flags,hf]
  calc
    _ ≤ (A.facets S).card * (A.rankV S - 1).factorial :=
      Nat.mul_le_mul_right _ (rank_le_facets_card hr hs)
    _ = ∑ _F ∈ A.facets S, (A.rankV S - 1).factorial := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro F hF
      have he := mem_facets.mp hF
      rw [rank_facet he,Nat.add_sub_cancel]
      exact flags_lower (.step hr he) he.1.2.1
termination_by S.card
decreasing_by exact Finset.card_lt_card he.2.1

#print axioms Ex.facets_above
#print axioms rank_le_facets_card
#print axioms flags_lower

end Winter.Cloud
