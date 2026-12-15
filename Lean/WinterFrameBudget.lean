import WinterRowPair
import WinterContent

/-! Small sets of vertices controlling positive affine extensions. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {F S T : Finset L}

structure Determines (A : Cloud L) (T F : Finset L) : Prop where
  sub : T ⊆ F
  size : T.card = A.rankV F
  zero : ∀ u ∈ A.V, (∀ i ∈ T, u i = 0) → ∀ i ∈ F, u i = 0

theorem Determines.eq (h : A.Determines T F) {u v : Func L} (hu : u ∈ A.V) (hv : v ∈ A.V)
    (e : ∀ i ∈ T, u i = v i) : ∀ i ∈ F, u i = v i :=
  fun i hi => sub_eq_zero.mp (h.zero _ (A.V.sub_mem hu hv)
    (fun _ hj => sub_eq_zero.mpr (e _ hj)) i hi)

theorem determining_set {F : Finset L} (hr : A.Reached F) (hn : F.Nonempty) :
    ∃ T, A.Determines T F := by
  by_cases h : F.card = 1
  · exact ⟨F,Finset.Subset.refl _,h.trans (A.rank_point h).symm,fun _ _ e => e⟩
  obtain ⟨J,hJ⟩ := facet_at hr (by have := Finset.card_pos.mpr hn; omega)
  have hj := mem_facets.mp hJ
  obtain ⟨T,ht⟩ := determining_set (.step hr hj) hj.1.2.1
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hj.2.1.2
  obtain ⟨hx,hxn⟩ := Finset.mem_sdiff.mp hx
  refine ⟨insert x T,Finset.insert_subset hx (Finset.Subset.trans ht.sub hj.1.1),?_,?_⟩
  · rw [Finset.card_insert_of_notMem (fun hm => hxn (ht.sub hm)),ht.size,rank_facet hj]
  intro u hu he
  obtain ⟨c,hc⟩ := A.proportional hj hu
    (ht.zero u hu (fun i hi => he i (Finset.mem_insert_of_mem hi)))
  have h0 := mul_eq_zero.mp ((hc _ hx).symm.trans (he _ (Finset.mem_insert_self _ _)))
  have hz := h0.resolve_right ((A.sl hj).2.2 _ hx hxn).ne'
  exact fun i hi => by rw [hc i hi,hz,zero_mul]
termination_by F.card
decreasing_by exact Finset.card_lt_card hj.2.1

def Hits (A : Cloud L) (S F T : Finset L) : Prop :=
  T ⊆ F ∧ ∀ r ∈ A.V, (∀ z ∈ S, r z = 0 ∨ r z = 1) →
    (∃ z ∈ F, r z = 1) → ∃ z ∈ T, r z = 1

theorem Determines.hits (h : A.Determines T F) (hf : F ⊆ S) : A.Hits S F T := by
  refine ⟨h.sub,?_⟩
  rintro r hr hb ⟨z,hz,e⟩
  by_contra! hn
  exact one_ne_zero (e.symm.trans (h.zero r hr
    (fun j hj => (hb j (hf (h.sub hj))).resolve_right (hn _ hj)) z hz))

def HasDeltas (A : Cloud L) (S T : Finset L) : Prop :=
  ∃ r : L → Func L, (∀ i ∈ T, r i ∈ A.V) ∧
    (∀ i ∈ T, ∀ z ∈ S, r i z = 0 ∨ r i z = 1) ∧
    ∀ i ∈ T, ∀ j ∈ T, r i j = if i = j then 1 else 0

/-- Either one vertex can be omitted from all counts of nonzero binary
rows, or all the delta functions lift to binary ambient coordinates. -/
theorem Determines.alternative (h : A.Determines T F) (hf : F ⊆ S) :
    (∃ B, A.Hits S F B ∧ B.card < A.rankV F) ∨ A.HasDeltas S T := by
  by_cases he : ∃ i ∈ T, A.Hits S F (T.erase i)
  · obtain ⟨i,hi,he⟩ := he
    exact Or.inl ⟨_,he,by rw [← h.size]; exact Finset.card_erase_lt_of_mem hi⟩
  right
  push Not at he
  have aux (i) (hi : i ∈ T) : ∃ r ∈ A.V, (∀ z ∈ S, r z = 0 ∨ r z = 1) ∧
      ∀ j ∈ T, r j = if i = j then 1 else 0 := by
    have hn := he i hi
    unfold Hits at hn
    push Not at hn
    obtain ⟨r,hr,hb,hnz,h0⟩ := hn (Finset.Subset.trans (Finset.erase_subset _ _) h.sub)
    obtain ⟨k,hk,hk'⟩ := (h.hits hf).2 r hr hb hnz
    obtain rfl : k = i := by_contra fun ne => h0 _ (Finset.mem_erase.mpr ⟨ne,hk⟩) hk'
    refine ⟨r,hr,hb,fun j hj => ?_⟩
    split
    · rename_i e
      rwa [← e]
    rename_i ne
    exact (hb j (hf (h.sub hj))).resolve_right (h0 j (Finset.mem_erase.mpr ⟨Ne.symm ne,hj⟩))
  choose! r hr hb hd using aux
  exact ⟨r,hr,hb,hd⟩

/-- Peel a binary ambient slack at its first contact. The sum over any
hitting set pays for all coefficients in the decomposition. -/
theorem Hits.extend (h : A.Hits S F T) (ht : A.TwoLevel S) (hf : A.Ex F S)
    (u : Func L) (hu : u ∈ A.V) (hp : ∀ i ∈ F, 0 ≤ u i) :
    ∃ v ∈ A.V, (∀ i ∈ F, v i = u i) ∧ ∀ i ∈ S, 0 ≤ v i ∧ v i ≤ ∑ j ∈ T, u j := by
  by_cases hall : ∀ i ∈ F, u i = 0
  · refine ⟨0,A.V.zero_mem,fun i hi => (hall i hi).symm,fun i _ => ?_⟩
    exact ⟨le_rfl,Finset.sum_nonneg (fun j hj => hp _ (h.1 hj))⟩
  push Not at hall
  obtain ⟨i,hi,hn⟩ := hall
  obtain ⟨r,hr,hb,hs,hr1⟩ : ∃ r ∈ A.V, (∀ z ∈ S, r z = 0 ∨ r z = 1) ∧
      (∀ z ∈ F, u z = 0 → r z = 0) ∧ ∃ z ∈ F, r z = 1 := by
    by_cases ex : ∃ z ∈ F, u z = 0
    · obtain ⟨z,hz',he⟩ := ex
      have hx := A.zeros hu hp hz' he
      obtain ⟨G,hg,hsub⟩ := A.over hx ⟨hx.1,fun h => hn (Finset.mem_filter.mp (h hi)).2⟩
      obtain ⟨r,hr,h0,h1,hb⟩ := ht.lift hf hg
      obtain ⟨j,hj⟩ := Finset.sdiff_nonempty.mpr hg.2.1.2
      obtain ⟨hj,hj'⟩ := Finset.mem_sdiff.mp hj
      exact ⟨r,hr,hb,fun k hk he => h0 _ (hsub (Finset.mem_filter.mpr ⟨hk,he⟩)),
        j,hj,h1 j hj hj'⟩
    exact ⟨1,A.unit,fun _ _ => Or.inr rfl,fun j hj he => (ex ⟨j,hj,he⟩).elim,i,hi,rfl⟩
  obtain ⟨k,hk,hmin⟩ := (F.filter fun j => r j = 1).exists_min_image u
    (Finset.filter_nonempty_iff.mpr hr1)
  obtain ⟨hk,hk'⟩ := Finset.mem_filter.mp hk
  let v := u - u k • r
  have hv := A.V.sub_mem hu (A.V.smul_mem (u k) hr)
  have hvp (j) (hj : j ∈ F) : 0 ≤ v j := by
    rcases hb j (hf.1 hj) with e | e
    · simpa [v,e] using hp j hj
    simpa [v,e] using hmin j (Finset.mem_filter.mpr ⟨hj,e⟩)
  have hsmall : F.filter (fun j => v j ≠ 0) ⊂ F.filter (fun j => u j ≠ 0) := by
    constructor
    · intro j hj
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hj,fun e => hj' (by simp [v,e,hs j hj e])⟩
    intro he
    have hn' : u k ≠ 0 := fun e => one_ne_zero (hk'.symm.trans (hs k hk e))
    exact (Finset.mem_filter.mp (he (Finset.mem_filter.mpr ⟨hk,hn'⟩))).2 (by simp [v,hk'])
  obtain ⟨w,hw,he,hbd⟩ := Hits.extend h ht hf v hv hvp
  refine ⟨w + u k • r,A.V.add_mem hw (A.V.smul_mem _ hr),?_,?_⟩
  · intro j hj
    simp [he _ hj,v]
  intro z hz
  obtain ⟨a,ha,ha'⟩ := h.2 r hr hb hr1
  have hsum : 1 ≤ ∑ j ∈ T, r j :=
    ha'.symm.trans_le (Finset.single_le_sum
      (fun j hj => by rcases hb j (hf.1 (h.1 hj)) with e|e <;> simp [e]) ha)
  obtain ⟨hlo,hup⟩ := hbd z hz
  simp only [v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hup
  have hpos := hp k hk
  have hbig := mul_le_mul_of_nonneg_left hsum hpos
  change 0 ≤ w z + u k * r z ∧ w z + u k * r z ≤ _
  rcases hb z hz with e|e <;> rw [e] <;> constructor <;> linarith
termination_by (F.filter fun j => u j ≠ 0).card
decreasing_by exact Finset.card_lt_card hsmall

#print axioms determining_set
#print axioms Determines.alternative
#print axioms Hits.extend
end Winter.Cloud
