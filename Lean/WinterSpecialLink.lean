import WinterSpecialCompletion

/-! The link of a partial special simplex is supported on an exposed
face. Its proper facet traces are single facets whenever the link
contains at least two vertices. -/
noncomputable section
open scoped Classical
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S U V T F G : Finset L} {x y : L}
  {r : ℝ} {c : StrongDual ℝ (A.Space S)}

def specialLink (A : Cloud L) (S U : Finset L) : Finset L :=
  S.filter fun i => ∀ F, A.MaxFace F S → ¬ U ⊆ F → i ∈ F

theorem mem_specialLink : x ∈ A.specialLink S U ↔
    x ∈ S ∧ ∀ F, A.MaxFace F S → ¬ U ⊆ F → x ∈ F := Finset.mem_filter

theorem specialLink_disjoint (hr : A.Reached S) (hs : 1 < S.card) :
    Disjoint U (A.specialLink S U) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨F,hf,hn⟩ := avoids_vertex hr hs (mem_specialLink.mp hj).1
  exact hn ((mem_specialLink.mp hj).2 F hf (fun he => hn (he hi)))

theorem specialLink_ex (hn : (A.specialLink S U).Nonempty) :
    A.Ex (A.specialLink S U) S := by
  let R := (A.facets S).filter (fun F => ¬ U ⊆ F)
  let w := ∑ F ∈ R, A.slack F S
  have mem (F : Finset L) : F ∈ R ↔ A.MaxFace F S ∧ ¬ U ⊆ F := by
    unfold R
    rw [Finset.mem_filter,mem_facets]
  refine ⟨Finset.filter_subset _ _,hn,w,A.V.sum_mem (fun F hF => (A.sl ((mem F).mp hF).1).1),
    ?_,?_⟩
  · intro i hi
    unfold w
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro F hF
    obtain ⟨hf,hsub⟩ := (mem F).mp hF
    exact (A.sl hf).2.1 _ ((mem_specialLink.mp hi).2 F hf hsub)
  intro i hi hn'
  rw [mem_specialLink] at hn'
  have hno : ¬ ∀ F, A.MaxFace F S → ¬ U ⊆ F → i ∈ F := fun h => hn' ⟨hi,h⟩
  push Not at hno
  obtain ⟨F,hf,hsub,hni⟩ := hno
  unfold w
  rw [Finset.sum_apply]
  apply lt_of_lt_of_le ((A.sl hf).2.2 _ hi hni)
  apply Finset.single_le_sum _ ((mem F).mpr ⟨hf,hsub⟩)
  intro G hG
  have hg := ((mem G).mp hG).1
  exact if e : i ∈ G then ((A.sl hg).2.1 _ e).ge else ((A.sl hg).2.2 _ hi e).le

theorem PartialSpecial.link_subset (h : A.PartialSpecial S T) (hu : U ⊆ T) :
    T \ U ⊆ A.specialLink S U := by
  intro i hi
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  refine mem_specialLink.mpr ⟨h.subset hi,?_⟩
  intro F hf hsub
  obtain ⟨j,hj,hjn⟩ := Finset.not_subset.mp hsub
  exact ((iff_pairs.mp h).2 j (hu hj) i hi (fun e => hn (e ▸ hj)) F hf).resolve_left hjn

theorem PartialSpecial.insert_of_link (h : A.PartialSpecial S U) (hx : x ∈ A.specialLink S U) :
    A.PartialSpecial S (insert x U) := by
  obtain ⟨hx,hmem⟩ := mem_specialLink.mp hx
  refine ⟨Finset.insert_subset hx h.subset,fun F hf => ?_⟩
  by_cases hsub : U ⊆ F
  · have h1 : insert x U \ F ⊆ {x} := by
      intro i hi
      obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp hi).resolve_right (fun e => hn (hsub e)))
    exact (Finset.card_le_card h1).trans_eq (Finset.card_singleton x)
  have h1 : insert x U \ F ⊆ U \ F := by
    intro i hi
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_insert.mp hi).resolve_left
      (fun e => hn (e.symm ▸ hmem F hf hsub)),hn⟩
  exact (Finset.card_le_card h1).trans (h.meets hf)

theorem PartialSpecial.link_size (h : A.PartialSpecial S U) (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hr : A.Reached S) (hs : 1 < S.card) :
    r - (U.card : ℝ) ≤ ((A.specialLink S U).card : ℝ) := by
  obtain ⟨T,hsub,hT,he,_⟩ := h.complete hc ht hr hs
  have h1 := Finset.card_le_card ((hT.partial_of_subset (Finset.Subset.refl _)).link_subset hsub)
  rw [Finset.card_sdiff_of_subset hsub] at h1
  rw [he]
  exact sub_le_iff_le_add.mpr (show (T.card : ℝ) ≤ (A.specialLink S U).card + (U.card : ℝ)
    by exact_mod_cast Nat.sub_le_iff_le_add.mp h1)

theorem PartialSpecial.link_facet (h : A.PartialSpecial S U) (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hr : A.Reached S) (hs : 1 < S.card) (ha : U.card + (2 : ℝ) ≤ r)
    (hf : A.MaxFace F S) (hu : U ⊆ F) :
    A.MaxFace (A.specialLink S U ∩ F) (A.specialLink S U) := by
  let W := A.specialLink S U
  obtain ⟨T,huT,hT,he,_⟩ := h.complete hc ht hr hs
  have hsub : T \ U ⊆ W := (hT.partial_of_subset (Finset.Subset.refl _)).link_subset huT
  have hcard : 1 < (T \ U).card := by
    rw [Finset.card_sdiff_of_subset huT]
    have h1 : U.card + 2 ≤ T.card := by rw [he] at ha; exact_mod_cast ha
    omega
  have hne : (W ∩ F).Nonempty := by
    by_contra hn
    have hp : T \ U ⊆ T \ F := fun i hi => Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hi).1,fun e => hn ⟨i,Finset.mem_inter.mpr ⟨hsub hi,e⟩⟩⟩
    exact hcard.not_ge ((Finset.card_le_card hp).trans_eq (hT.meets hf))
  have hW := specialLink_ex (U := U) (hne.mono Finset.inter_subset_left)
  have hw : A.Ex (W ∩ F) W := by
    refine ⟨Finset.inter_subset_left,hne,A.slack F S,(A.sl hf).1,
      fun _ hi => (A.sl hf).2.1 _ (Finset.mem_inter.mp hi).2,?_⟩
    exact fun _ hi hn => (A.sl hf).2.2 _ (hW.1 hi) (fun e => hn (Finset.mem_inter.mpr ⟨hi,e⟩))
  have hp : W ∩ F ⊂ W := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (T \ F).card by rw [hT.meets hf]; norm_num)
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    have hiW := hsub (Finset.mem_sdiff.mpr ⟨hi,fun e => hn (hu e)⟩)
    exact ⟨hw.1,fun e => hn (Finset.mem_inter.mp (e hiW)).2⟩
  refine ⟨hw,hp,?_⟩
  intro G hg hFG hgw i hi
  have hiW := hg.1 hi
  refine Finset.mem_inter.mpr ⟨hiW,?_⟩
  by_contra hn
  obtain ⟨y,hy,hny⟩ := Finset.not_subset.mp hgw.2
  obtain ⟨J,hj,hgj,hyn⟩ := (hg.trans hW).over_avoiding (hW.1 hy) hny
  have huj : U ⊆ J := by_contra (fun e => hyn ((mem_specialLink.mp hy).2 J hj e))
  obtain ⟨V,hins,hV,_⟩ := (h.insert_of_link hiW).complete hc ht hr hs
  obtain ⟨hiV,huV⟩ := Finset.insert_subset_iff.mp hins
  have hVw := (hV.partial_of_subset (Finset.Subset.refl _)).link_subset huV
  have hvj : V ⊆ J := by
    intro z hz
    by_cases hz' : z ∈ U
    · exact huj hz'
    by_cases e : i = z
    · exact e ▸ hgj hi
    have hzF := ((PartialSpecial.iff_pairs.mp (hV.partial_of_subset
      (Finset.Subset.refl _))).2 i hiV z hz e F hf).resolve_left hn
    exact hgj (hFG (Finset.mem_inter.mpr ⟨hVw (Finset.mem_sdiff.mpr ⟨hz,hz'⟩),hzF⟩))
  have e := hV.meets hj
  simp [Finset.sdiff_eq_empty_iff_subset.mpr hvj] at e

#print axioms specialLink_ex
#print axioms PartialSpecial.link_size
#print axioms PartialSpecial.link_facet
end Winter.Cloud
