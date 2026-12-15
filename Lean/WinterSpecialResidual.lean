import WinterSpecialLink

/-! The special simplices of the exposed link are exactly the residual
sets in completions. The common slack parameter drops by the size
of the chosen partial simplex. At the last step completion is unique. -/
noncomputable section
open scoped Classical
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S U V T F : Finset L} {x y : L}
  {r : ℝ} {c : StrongDual ℝ (A.Space S)}

private theorem diff_union_left (hu : U ⊆ F) : (U ∪ V) \ F = V \ F := by
  ext i
  simp only [Finset.mem_sdiff,Finset.mem_union]
  exact ⟨fun ⟨h,hn⟩ => ⟨h.resolve_left (fun e => hn (hu e)),hn⟩,
    fun ⟨h,hn⟩ => ⟨.inr h,hn⟩⟩

theorem PartialSpecial.link_simplex_iff (h : A.PartialSpecial S U)
    (hc : A.CommonSlackCenter S c r) (ht : A.TwoLevel S) (hr : A.Reached S)
    (hs : 1 < S.card) (ha : U.card + (2 : ℝ) ≤ r) (hv : V ⊆ A.specialLink S U) :
    A.SpecialSimplex (A.specialLink S U) V ↔ A.SpecialSimplex S (U ∪ V) := by
  have hsize : 1 < (A.specialLink S U).card := by
    have : (1:ℝ) < (A.specialLink S U).card := by linarith [h.link_size hc ht hr hs]
    exact_mod_cast this
  have he := specialLink_ex (Finset.card_pos.mp (Nat.zero_lt_of_lt hsize))
  constructor
  · intro hh
    refine ⟨Finset.union_subset h.subset (hv.trans he.1),?_⟩
    intro F hf
    by_cases hu : U ⊆ F
    · have eq : (U ∪ V) \ F = V \ (A.specialLink S U ∩ F) := by
        rw [diff_union_left hu]
        ext i
        simp only [Finset.mem_sdiff,Finset.mem_inter]
        exact ⟨fun ⟨hi,hn⟩ => ⟨hi,fun e => hn e.2⟩,fun ⟨hi,hn⟩ => ⟨hi,fun e => hn ⟨hv hi,e⟩⟩⟩
      rw [eq]
      exact hh.meets (h.link_facet hc ht hr hs ha hf hu)
    have hv' : V ⊆ F := fun _ hi => (mem_specialLink.mp (hv hi)).2 F hf hu
    rw [Finset.union_comm,diff_union_left hv']
    exact le_antisymm (h.meets hf) (Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hu))
  intro hh
  refine ⟨hv,?_⟩
  intro G hg
  obtain ⟨F,hf,heq⟩ := he.lift_facet hg
  obtain ⟨x,hx,hn⟩ := Finset.not_subset.mp hg.2.1.2
  have hu : U ⊆ F := by_contra (fun e => hn ((heq x hx).mp ((mem_specialLink.mp hx).2 F hf e)))
  have eq : V \ G = V \ F := by
    ext i
    by_cases hi : i ∈ V
    · simp [hi,heq i (hv hi)]
    simp [hi]
  rw [eq,← diff_union_left hu]
  exact hh.meets hf

theorem PartialSpecial.link_center (h : A.PartialSpecial S U) (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hr : A.Reached S) (hs : 1 < S.card) (ha : U.card + (2 : ℝ) ≤ r) :
    A.Ex (A.specialLink S U) S ∧ A.TwoLevel (A.specialLink S U) ∧
      ∃ d, A.CommonSlackCenter (A.specialLink S U) d (r - U.card) := by
  have hsize : 1 < (A.specialLink S U).card := by
    have : (1:ℝ) < (A.specialLink S U).card := by linarith [h.link_size hc ht hr hs]
    exact_mod_cast this
  have he := specialLink_ex (Finset.card_pos.mp (Nat.zero_lt_of_lt hsize))
  obtain ⟨T,hu,hT,heq,_⟩ := h.complete hc ht hr hs
  have hv := (hT.partial_of_subset (Finset.Subset.refl _)).link_subset hu
  have hh := (h.link_simplex_iff hc ht hr hs ha hv).mpr (by
    rwa [Finset.union_sdiff_of_subset hu])
  have hc' := hh.center (ht.face he) (reached_of_ex hr he) hsize
  have e : r - U.card = ((T \ U).card : ℝ) := by
    rw [heq,Finset.card_sdiff_of_subset hu,Nat.cast_sub (Finset.card_le_card hu)]
  rw [e]
  exact ⟨he,ht.face he,_,hc'⟩

theorem PartialSpecial.last_link (h : A.PartialSpecial S U) (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hr : A.Reached S) (hs : 1 < S.card) (ha : U.card + (1 : ℝ) = r) :
    (A.specialLink S U).card = 1 := by
  have hle : (1:ℝ) ≤ (A.specialLink S U).card := by linarith [h.link_size hc ht hr hs]
  refine le_antisymm (Finset.card_le_one.mpr ?_) (by exact_mod_cast hle)
  have eq (i) (hi : i ∈ A.specialLink S U) : r • c = A.ev S i + ∑ j ∈ U, A.ev S j := by
    obtain ⟨T,hsu,_,he,he'⟩ := (h.insert_of_link hi).complete hc ht hr hs
    have hn : i ∉ U := fun e => Finset.disjoint_left.mp (specialLink_disjoint hr hs) e hi
    have e : insert i U = T := Finset.eq_of_subset_of_card_le hsu (by
      rw [Finset.card_insert_of_notMem hn]
      exact_mod_cast (he.symm.trans ha.symm).le)
    rw [he',← e,Finset.sum_insert hn]
  intro i hi j hj
  by_contra hn
  have he : A.ev S i = A.ev S j := by
    ext w
    have ez := congrArg (fun f : StrongDual ℝ (A.Space S) => f w)
      ((eq i hi).symm.trans (eq j hj))
    exact add_right_cancel (show A.ev S i w + (∑ k ∈ U, A.ev S k) w =
      A.ev S j w + (∑ k ∈ U, A.ev S k) w from ez)
  have hi' := (mem_specialLink.mp hi).1
  have hj' := (mem_specialLink.mp hj).1
  obtain ⟨u,hu,h0,h1⟩ := A.exposed i (A.inside hr hi')
  have e := congrArg (fun f : StrongDual ℝ (A.Space S) => f (A.rep S u hu)) he
  change A.ev S i (A.rep S u hu) = A.ev S j (A.rep S u hu) at e
  rw [ev_apply,ev_apply,at_rep hi',at_rep hj',h0] at e
  exact (h1 j (A.inside hr hj') (Ne.symm hn)).ne e

#print axioms PartialSpecial.link_simplex_iff
#print axioms PartialSpecial.link_center
#print axioms PartialSpecial.last_link
end Winter.Cloud
