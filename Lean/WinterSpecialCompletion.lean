import WinterSpecialSimplex

/-! Every partial special simplex extends to a special simplex, so the
pairwise compatibility complex has all maximal faces of the same size. -/
noncomputable section
open scoped Classical
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S U V T F : Finset L} {x y : L}
  {r : ℝ} {c : StrongDual ℝ (A.Space S)}

structure PartialSpecial (A : Cloud L) (S U : Finset L) : Prop where
  subset : U ⊆ S
  meets : ∀ ⦃F⦄, A.MaxFace F S → (U \ F).card ≤ 1

theorem PartialSpecial.iff_pairs : A.PartialSpecial S U ↔ U ⊆ S ∧
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ F, A.MaxFace F S → x ∈ F ∨ y ∈ F := by
  refine ⟨fun h => ⟨h.subset,?_⟩,fun ⟨hs,h⟩ => ⟨hs,?_⟩⟩
  · intro x hx y hy hn F hf
    by_contra! he
    exact hn (Finset.card_le_one.mp (h.meets hf) _ (Finset.mem_sdiff.mpr ⟨hx,he.1⟩)
      _ (Finset.mem_sdiff.mpr ⟨hy,he.2⟩))
  intro F hf
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_sdiff.mp hy
  by_contra hn
  exact hy' ((h x hx y hy hn F hf).resolve_left hx')

theorem SpecialSimplex.partial_of_subset (h : A.SpecialSimplex S T) (hu : U ⊆ T) :
    A.PartialSpecial S U := by
  refine ⟨hu.trans h.subset,fun F hf => ?_⟩
  exact (Finset.card_le_card (Finset.sdiff_subset_sdiff hu (Finset.Subset.refl F))).trans_eq
    (h.meets hf)

theorem PartialSpecial.complete (hu : A.PartialSpecial S U) (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hr : A.Reached S) (hs : 1 < S.card) :
    ∃ T, U ⊆ T ∧ A.SpecialSimplex S T ∧ r = (T.card : ℝ) ∧ r • c = ∑ i ∈ T, A.ev S i := by
  let p := r • c - ∑ i ∈ U, A.ev S i
  have e (F) (hf : A.MaxFace F S) : p (ht.row F) = 1 - ((U \ F).card : ℝ) := by
    change r * c (ht.row F) - (∑ i ∈ U, A.ev S i) (ht.row F) = _
    rw [hc.row ht hf,ht.row_sum hf hu.subset]
  have hp : ht.integralState p := by
    intro F hf
    rw [e F hf]
    have h := hu.meets hf
    rcases show (U \ F).card = 0 ∨ (U \ F).card = 1 by omega with h0|h1
    · simp [h0]
    simp [h1]
  obtain ⟨V,hv,ev⟩ := ht.decompose hr hs p hp
  have hsum (F) (hf : A.MaxFace F S) : (V \ F).card + (U \ F).card = 1 := by
    have eq := e F hf
    rw [ev,ht.row_sum hf hv] at eq
    exact_mod_cast (eq_sub_iff_add_eq.mp eq)
  have hd : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨F,hf,hn⟩ := avoids_vertex hr hs (hu.subset hx)
    have h1 : 0 < (U \ F).card := Finset.card_pos.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hx,hn⟩⟩
    have h2 : 0 < (V \ F).card := Finset.card_pos.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hx',hn⟩⟩
    have := hsum F hf
    omega
  have he : r • c = ∑ i ∈ U ∪ V, A.ev S i := by
    rw [Finset.sum_union hd,← ev]
    unfold p
    abel
  have hsub := Finset.union_subset hu.subset hv
  refine ⟨U ∪ V,Finset.subset_union_left,⟨hsub,?_⟩,?_,he⟩
  · intro F hf
    have hm : (r • c) (ht.row F) = 1 := hc.row ht hf
    rw [he,ht.row_sum hf hsub] at hm
    exact_mod_cast hm
  have hm := congrArg (fun f : StrongDual ℝ (A.Space S) => f (A.unitVec S)) he
  change r*c (A.unitVec S) = (∑ i ∈ U ∪ V, A.ev S i) (A.unitVec S) at hm
  rw [hc.one,mul_one,sum_apply,Finset.sum_congr rfl
    (fun i hi => (ev_apply _ _ _ _).trans (A.at_unit (hsub hi))),
    Finset.sum_const,nsmul_eq_mul,mul_one] at hm
  exact hm

theorem CommonSlackCenter.through (hc : A.CommonSlackCenter S c r) (ht : A.TwoLevel S)
    (hr : A.Reached S) (hs : 1 < S.card) (hx : x ∈ S) :
    ∃ T, x ∈ T ∧ A.SpecialSimplex S T ∧ r = (T.card : ℝ) ∧ r • c = ∑ i ∈ T, A.ev S i := by
  have hu : A.PartialSpecial S {x} :=
    ⟨Finset.singleton_subset_iff.mpr hx,fun _ _ =>
      (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_singleton x)⟩
  simpa only [Finset.singleton_subset_iff] using hu.complete hc ht hr hs

theorem CommonSlackCenter.maximal_iff (hc : A.CommonSlackCenter S c r) (ht : A.TwoLevel S)
    (hr : A.Reached S) (hs : 1 < S.card) :
    A.SpecialSimplex S U ↔ A.PartialSpecial S U ∧
      ∀ V, A.PartialSpecial S V → U ⊆ V → V ⊆ U := by
  refine ⟨fun h => ⟨h.partial_of_subset (Finset.Subset.refl _),?_⟩,?_⟩
  · intro V hv huv x hx
    obtain ⟨F,hf,hn⟩ := avoids_vertex hr hs (hv.subset hx)
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (U \ F).card by rw [h.meets hf]; norm_num)
    have hy' := Finset.mem_sdiff.mp hy
    have eq := Finset.card_le_one.mp (hv.meets hf) x (Finset.mem_sdiff.mpr ⟨hx,hn⟩)
      y (Finset.mem_sdiff.mpr ⟨huv hy'.1,hy'.2⟩)
    exact eq.symm ▸ hy'.1
  rintro ⟨hu,hm⟩
  obtain ⟨T,hsub,hT,_⟩ := hu.complete hc ht hr hs
  exact Finset.Subset.antisymm (hm T (hT.partial_of_subset (Finset.Subset.refl _)) hsub) hsub ▸ hT

#print axioms PartialSpecial.complete
#print axioms CommonSlackCenter.through
#print axioms CommonSlackCenter.maximal_iff
end Winter.Cloud
