import WinterTwoLevel

/-! A binary effect whose oscillation grows across a two-level facet
contains two ambient slack rows already witnessing that growth. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S Q F : Finset L} {x y : L}

/-- One row of the normalized vertex-facet slack matrix. -/
def Row (A : Cloud L) (S : Finset L) (u : Func L) : Prop :=
  u ∈ A.V ∧ ∃ G, A.MaxFace G S ∧ (∀ z ∈ G, u z = 0) ∧ ∀ z ∈ S, z ∉ G → u z = 1

theorem Row.binary {u : Func L} (hr : A.Row S u) (z) (hz : z ∈ S) :
    u z = 0 ∨ u z = 1 := by
  obtain ⟨_,G,_,h0,h1⟩ := hr
  exact if h : z ∈ G then Or.inl (h0 z h) else Or.inr (h1 z hz h)

theorem Row.effect {u : Func L} (hr : A.Row S u) : Effect S u := by
  intro z hz
  rcases hr.binary z hz with h|h <;> simp [h]

/-- For a facet, all affine representatives of one restriction have
the same differences along the opposite level. -/
theorem TwoLevel.equal_diff (ht : A.TwoLevel Q) (h : A.MaxFace F Q)
    (hx : x ∈ Q) (hxf : x ∉ F) (hy : y ∈ Q) (hyf : y ∉ F)
    {u v : Func L} (hu : u ∈ A.V) (hv : v ∈ A.V) (he : ∀ z ∈ F, u z = v z) :
    u x - u y = v x - v y := by
  obtain ⟨g,hg,h0,h1⟩ := ht h
  obtain ⟨a,ha⟩ := A.proportional h hg h0
  obtain ⟨b,hb⟩ := A.proportional h (A.V.sub_mem hu hv) (fun z hz => sub_eq_zero.mpr (he z hz))
  have hx' := (ha _ hx).symm.trans (h1 x hx hxf)
  have hy' := (ha _ hy).symm.trans (h1 y hy hyf)
  have han : a ≠ 0 := fun h' => by simp [h'] at hx'
  have heq := mul_left_cancel₀ han (hx'.trans hy'.symm)
  have hx'' : u x - v x = b * A.slack F Q x := hb _ hx
  have hy'' : u y - v y = b * A.slack F Q y := hb _ hy
  rw [heq] at hx''
  linarith

/-- Greedy subtraction of one normalized ambient slack. Its restriction
is supported in the ones of the given effect, and hits at least one. -/
theorem TwoLevel.peel (ht : A.TwoLevel S) (hf : A.Ex F S)
    {u : Func L} (hu : u ∈ A.V) (hb : ∀ z ∈ F, u z = 0 ∨ u z = 1)
    (hz : ∃ i ∈ F, u i = 0) (ho : ∃ j ∈ F, u j = 1) :
    ∃ r, A.Row S r ∧ (∀ z ∈ F, r z ≤ u z) ∧ ∃ z ∈ F, r z = 1 := by
  obtain ⟨i,hi,hi0⟩ := hz
  obtain ⟨j,hj,hj1⟩ := ho
  have hp (z) (hz : z ∈ F) : 0 ≤ u z := by rcases hb z hz with h|h <;> simp [h]
  have hex := A.zeros hu hp hi hi0
  have hn : ¬ F ⊆ F.filter (fun z => u z = 0) := fun hs =>
    one_ne_zero (hj1.symm.trans (Finset.mem_filter.mp (hs hj)).2)
  obtain ⟨B,hB,hsub⟩ := A.over hex ⟨hex.1,hn⟩
  obtain ⟨G,hG,he⟩ := hf.lift_facet hB
  obtain ⟨r,hr,h0,h1⟩ := ht hG
  have hrow : A.Row S r := ⟨hr,G,hG,h0,h1⟩
  obtain ⟨z,hz⟩ := Finset.sdiff_nonempty.mpr hB.2.1.2
  obtain ⟨hz,hzn⟩ := Finset.mem_sdiff.mp hz
  refine ⟨r,hrow,?_,z,hz,h1 z (hf.1 hz) (mt (he z hz).mp hzn)⟩
  intro k hk
  rcases hb k hk with h|h
  · exact le_of_eq ((h0 _ ((he k hk).mpr (hsub (Finset.mem_filter.mpr ⟨hk,h⟩)))).trans h.symm)
  exact (hrow.effect k (hf.1 hk)).2.trans_eq h.symm

def Rises (A : Cloud L) (S : Finset L) (x y : L) (r : Func L) : Prop :=
  A.Row S r ∧ r x = 1 ∧ r y = 0

/-- One positive difference gives a row. A difference above one
gives two disjoint rows on the facet, both increasing from y to x. -/
theorem TwoLevel.extract (ht : A.TwoLevel S) (hq : A.Ex Q S) (h : A.MaxFace F Q)
    (hx : x ∈ Q) (hxf : x ∉ F) (hy : y ∈ Q) (hyf : y ∉ F)
    (u : Func L) (hu : u ∈ A.V) (hb : ∀ z ∈ F, u z = 0 ∨ u z = 1)
    (hd : 0 < u x - u y) :
    ∃ r, A.Rises S x y r ∧ (∀ z ∈ F, r z ≤ u z) ∧
      (1 < u x - u y → ∃ s, A.Rises S x y s ∧ ∀ z ∈ F, r z + s z ≤ u z) := by
  have hs := h.1.trans hq
  have hconst (c : ℝ) (hc : ∀ z ∈ F, u z = c) : False := by
    have e := (ht.face hq).equal_diff h hx hxf hy hyf hu (A.V.smul_mem c A.unit)
      (fun z hz => by simp [hc z hz])
    simp at e
    exact hd.ne' e
  have hz : ∃ z ∈ F, u z = 0 := by
    by_contra! hn
    exact hconst 1 (fun z h' => (hb z h').resolve_left (hn z h'))
  have ho : ∃ z ∈ F, u z = 1 := by
    by_contra! hn
    exact hconst 0 (fun z h' => (hb z h').resolve_right (hn z h'))
  obtain ⟨r,hr,hru,i,hi,hi1⟩ := ht.peel hs hu hb hz ho
  let v := u - r
  have hv : v ∈ A.V := A.V.sub_mem hu hr.1
  have hvb (z) (hz : z ∈ F) : v z = 0 ∨ v z = 1 := by
    change u z - r z = 0 ∨ u z - r z = 1
    rcases hb z hz with h'|h' <;> rcases hr.binary z (hs.1 hz) with e|e <;>
      first | left; linarith [hru z hz] | right; linarith [hru z hz]
  have hsmall : F.filter (fun z => v z = 1) ⊂ F.filter (fun z => u z = 1) := by
    constructor
    · intro z hz
      obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
      change u z - r z = 1 at he
      exact Finset.mem_filter.mpr ⟨hz,(hb z hz).resolve_left
        (by linarith [(hr.effect z (hs.1 hz)).1])⟩
    intro hh
    have hi' := (hb i hi).resolve_left (by linarith [hru i hi])
    have hh' : u i - r i = 1 := (Finset.mem_filter.mp (hh (Finset.mem_filter.mpr ⟨hi,hi'⟩))).2
    linarith
  have ih := fun h' => TwoLevel.extract ht hq h hx hxf hy hyf v hv hvb h'
  by_cases hpos : r y < r x
  · have h1 : r x = 1 := (hr.binary x (hq.1 hx)).resolve_left
      (by linarith [(hr.effect y (hq.1 hy)).1])
    have h0 : r y = 0 := (hr.binary y (hq.1 hy)).resolve_right (by linarith)
    refine ⟨r,⟨hr,h1,h0⟩,hru,fun hd' => ?_⟩
    obtain ⟨s,hss,hsv,_⟩ := ih (by simp only [v,Pi.sub_apply]; linarith)
    exact ⟨s,hss,fun z hz => by have := hsv z hz; simp only [v,Pi.sub_apply] at this; linarith⟩
  obtain ⟨s,hss,hsv,hi'⟩ := ih (by simp only [v,Pi.sub_apply]; linarith)
  have hvu (z) (hz : z ∈ F) : v z ≤ u z := sub_le_self _ (hr.effect z (hs.1 hz)).1
  refine ⟨s,hss,fun z hz => (hsv z hz).trans (hvu z hz),fun hd' => ?_⟩
  obtain ⟨t,ht',hts⟩ := hi' (by simp only [v,Pi.sub_apply]; linarith)
  exact ⟨t,ht',fun z hz => (hts z hz).trans (hvu z hz)⟩
termination_by (F.filter fun z => u z = 1).card
decreasing_by exact Finset.card_lt_card hsmall

#print axioms TwoLevel.equal_diff
#print axioms TwoLevel.peel
#print axioms TwoLevel.extract
end Winter.Cloud
