import WinterSpecialResidual
import WinterAntipodalFace

/-! In a Hanner face with common parameter greater than two, every
pair of vertices has a common neighbor in the compatibility graph. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter
namespace Cloud
variable {L : Type*} {A : Cloud L} {S U : Finset L} {x y : L}
  {r : ℝ} {c : StrongDual ℝ (A.Space S)}

theorem partial_single (hx : x ∈ S) : A.PartialSpecial S {x} :=
  ⟨Finset.singleton_subset_iff.mpr hx,fun _ _ =>
    (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_singleton x)⟩

theorem mem_single_link :
    y ∈ A.specialLink S {x} ↔ y ∈ S ∧ ∀ F, A.MaxFace F S → x ∈ F ∨ y ∈ F := by
  rw [mem_specialLink]
  simp only [Finset.singleton_subset_iff,or_iff_not_imp_left]

theorem CommonSlackCenter.link_value (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hr : A.Reached S) (hs : 1 < S.card)
    (hx : x ∈ S) {u : Func L} (hu : u ∈ A.V) {d : ℝ}
    (he : ∀ i ∈ A.specialLink S {x}, u i = d) :
    r * c (A.rep S u hu) = u x + (r-1) * d := by
  obtain ⟨T,hxT,hT,eq,es⟩ := hc.through ht hr hs hx
  have hmm := (hT.partial_of_subset (Finset.Subset.refl _)).link_subset
    (Finset.singleton_subset_iff.mpr hxT)
  have e (i) (hi : i ∈ T.erase x) : A.ev S i (A.rep S u hu) = d := by
    obtain ⟨hi',hi⟩ := Finset.mem_erase.mp hi
    rw [ev_apply,at_rep (hT.subset hi)]
    exact he _ (hmm (Finset.mem_sdiff.mpr ⟨hi,by simpa using hi'⟩))
  change (r • c) (A.rep S u hu) = _
  rw [es,sum_apply,← Finset.add_sum_erase _ _ hxT,ev_apply,at_rep hx hu,
    Finset.sum_congr rfl e,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hxT,eq,
    Nat.cast_sub (Finset.card_pos.mpr ⟨x,hxT⟩),Nat.cast_one]

theorem CommonSlackCenter.shared_neighbor (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hr : A.Reached S) (hs : 1 < S.card) (ha : 2 < r)
    (hsep : ∀ ⦃U V⦄, A.Ex U S → A.Ex V S → Disjoint U V →
      ∃ u ∈ A.V, Effect S u ∧ (∀ i ∈ U, u i = 1) ∧ ∀ i ∈ V, u i = 0)
    (hx : x ∈ S) (hy : y ∈ S) :
    ∃ z ∈ S, (∀ F, A.MaxFace F S → x ∈ F ∨ z ∈ F) ∧
      ∀ F, A.MaxFace F S → y ∈ F ∨ z ∈ F := by
  have hne (i) (hi : i ∈ S) : (A.specialLink S {i}).Nonempty := by
    have h := (partial_single hi).link_size hc ht hr hs
    rw [Finset.card_singleton,Nat.cast_one] at h
    have hp : (0 : ℝ) < (A.specialLink S {i}).card := by linarith
    exact Finset.card_pos.mp (by exact_mod_cast hp)
  suffices ¬ Disjoint (A.specialLink S {x}) (A.specialLink S {y}) by
    obtain ⟨z,hzx,hzy⟩ := Finset.not_disjoint_iff.mp this
    exact ⟨z,(mem_single_link.mp hzx).1,(mem_single_link.mp hzx).2,(mem_single_link.mp hzy).2⟩
  intro hd
  obtain ⟨u,hu,hb,h1,h0⟩ := hsep (specialLink_ex (hne x hx)) (specialLink_ex (hne y hy)) hd
  have ex := hc.link_value ht hr hs hx hu h1
  have ey := hc.link_value ht hr hs hy hu h0
  linarith [(hb x hx).1,(hb y hy).2]

end Cloud

theorem HannerFace.shared_neighbor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P S : Finset E} {x y : E} {r : ℝ}
    {c : StrongDual ℝ ((polytope P).Space S)}
    (h : HannerFace (convexHull ℝ (S : Set E))) (hs : S ⊆ vertices P)
    (hc : (polytope P).CommonSlackCenter S c r) (hn : 1 < S.card) (ha : 2 < r)
    (hx : x ∈ S) (hy : y ∈ S) :
    ∃ z ∈ S, (∀ F, (polytope P).MaxFace F S → x ∈ F ∨ z ∈ F) ∧
      ∀ F, (polytope P).MaxFace F S → y ∈ F ∨ z ∈ F := by
  have he : (polytope S).model.Cover := (cover_iff_extendsEffects S).mpr h.extendsEffects
  have ht : (polytope S).TwoLevel (vertices S) := Cloud.twoLevel_of_cover he
  have hr : (polytope S).Reached (vertices S) := .root
  rw [true_subset (P := P) hs] at ht hr
  have hc' : (polytope S).CommonSlackCenter S c r := ⟨hc.one,hc.positive,hc.normalized⟩
  exact hc'.shared_neighbor ht hr hn ha (fun _ _ => h.separate) hx hy

#print axioms Cloud.CommonSlackCenter.link_value
#print axioms HannerFace.shared_neighbor
end Winter
