import WinterBinary

/-! A geometric join in homogeneous coordinates is a partition of the
bottom vertices under which masking any affine function stays affine.
The lifted block data, including separation on the opposite layer, are
constructed from this property. -/
noncomputable section
open scoped Classical
open Set Module WinterBlocks AffineExtension
namespace Winter.Cloud
variable {L I : Type*} {A : Cloud L} {F S : Finset L}

structure Partition (A : Cloud L) (F : Finset L) (I : Type*) where
  part : L → I
  onto : ∀ i, ∃ z ∈ F, part z = i
  closed : ∀ (i : I) (u : A.Space F),
    (fun z : F => if part z.val = i then u.val z else 0) ∈ A.Space F

namespace Partition
variable (P : A.Partition F I)

def pick (i : I) : A.Space F →ₗ[ℝ] A.Space F where
  toFun u := ⟨_,P.closed i u⟩
  map_add' u v := by
    apply Subtype.ext
    funext z
    simp only [Submodule.coe_add,Pi.add_apply]
    split <;> simp
  map_smul' a u := by
    apply Subtype.ext
    funext z
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,RingHom.id_apply]
    split <;> simp

theorem at_pick (i : I) (u : A.Space F) {z} (hz : z ∈ F) :
    A.valAt F z (P.pick i u) = if P.part z = i then A.valAt F z u else 0 := by
  rw [at_mem hz,at_mem hz]
  rfl

def coord (x : L) (i : I) : StrongDual ℝ (A.Space F) :=
  ((A.probe F x).toLinearMap.comp (P.pick i)).toContinuousLinearMap

def q (i : I) (j : A.Bit F) := (A.prolong F (P.pick i j.val)).val

theorem q_at (i : I) (j : A.Bit F) {z} (hz : z ∈ F) :
    P.q i j z = if P.part z = i then A.valAt F z j.val else 0 := by
  rw [q,prolong_val _ _ _ _ hz,at_pick P i _ hz]

theorem q_coord (i : I) (j : A.Bit F) (x : L) :
    P.q i j x = A.bitForm F j (P.coord x i) := rfl

variable [Fintype I]

theorem sum_pick (u : A.Space F) : ∑ i, P.pick i u = u := by
  apply Subtype.ext
  funext z
  rw [← at_mem z.property,← at_mem z.property,map_sum]
  simp [P.at_pick _ _ z.property]

theorem sum_coord (x : L) : ∑ i, P.coord x i = A.probe F x := by
  apply ContinuousLinearMap.ext
  intro u
  rw [_root_.sum_apply]
  change ∑ i, A.probe F x (P.pick i u) = _
  rw [← map_sum,P.sum_pick]

omit [Fintype I] in
theorem card_gt {a b : I} (hne : a ≠ b) (P : A.Partition F I) : 1 < F.card := by
  obtain ⟨x,hx,hxa⟩ := P.onto a
  obtain ⟨y,hy,hyb⟩ := P.onto b
  exact Finset.one_lt_card.mpr ⟨x,hx,y,hy,fun he => hne (hxa.symm.trans (he ▸ hyb))⟩

variable (hc : A.model.Cover) (hr : A.Reached S) (h : A.MaxFace F S)
  {a b : I} (hne : a ≠ b)

def blocks (P : A.Partition F I) (hc : A.model.Cover) (hr : A.Reached S)
    (h : A.MaxFace F S) {a b : I} (hne : a ≠ b) : A.Blocks F S I (A.Bit F) where
  q := P.q
  unit := A.fullBit F
  mem i j := (A.prolong F (P.pick i j.val)).property
  bin z hz i j := by
    rw [P.q_at i j hz]
    split
    · exact j.property z hz
    exact .inl rfl
  support z hz := by
    refine ⟨P.part z,?_,?_⟩
    · rw [P.q_at _ _ hz,if_pos rfl]
      exact A.at_unit hz
    intro k hk j
    rw [P.q_at _ _ hz,if_neg hk.symm]
  compl i j := by
    refine ⟨A.flipBit F j,fun z hz => ?_⟩
    rw [P.q_at _ _ hz,P.q_at _ _ hz,P.q_at _ _ hz]
    split
    · exact map_sub _ _ _
    simp
  inj x y he := by
    apply probe_inj hc hr h
    rw [← P.sum_coord,← P.sum_coord]
    exact Finset.sum_congr rfl fun i _ =>
      (bit_presentation hc (.step hr h) (card_gt hne P)).separates (he i)

#print axioms blocks
end Partition
end Winter.Cloud

namespace Winter.Cloud
variable {L I : Type*} {A : Cloud L} {F S : Finset L}
namespace Partition
variable (P : A.Partition F I) [Fintype I]
  (hc : A.model.Cover) (hr : A.Reached S) (h : A.MaxFace F S)
  {a b : I} (hne : a ≠ b)

/-- Signed difference relation on the original ambient affine functions.
The selected vertices lie in the prescribed summands of the bottom join. -/
def Oriented (P : A.Partition F I) (S : Finset L) : Prop :=
  ∃ (s : ℝ) (p : Top F S → L), (s = 1 ∨ s = -1) ∧ (∀ x, p x ∈ F) ∧
    Function.Surjective (fun x => P.part (p x)) ∧
    ∀ u ∈ A.V, ∀ x y : Top F S, u x - u y = s * (u (p x) - u (p y))

include hc hr h hne

theorem orientation (hv : ((P.blocks hc hr h hne).data hc hr h).Vary) : P.Oriented S := by
  let M := (P.blocks hc hr h hne).data hc hr h
  have H := bit_presentation hc (.step hr h) (card_gt hne P)
  obtain ⟨s,c,w,hs,ho,hout,hm,hb⟩ := (P.blocks hc hr h hne).normal hc hr h hne hv
  choose y hy using fun i => Data.other_class (i := i) hne ho
  let d (x : Top F S) := P.coord x (c x) - P.coord (y (c x)) (c x)
  have he (x : Top F S) (j : A.Bit F) :
      A.bitForm F j (d x) = M.v x (c x) j - w (c x) j := by
    change M.v x (c x) j - M.v (y (c x)) (c x) j = _
    rw [show M.v (y (c x)) (c x) = w (c x) from hout (y (c x)) _ (hy (c x))]
  have hreal (x : Top F S) : ∃ z ∈ F, A.ev F z = s • d x := by
    change s • d x ∈ A.vertexSet F
    apply (H.realize ?_ ?_).1
    · rw [map_smul,smul_eq_mul,he]
      change s * (M.v x (c x) M.one - w (c x) M.one) = 1
      rw [show M.v x (c x) M.one - w (c x) M.one = s from hm x]
      rcases hs with h'|h' <;> simp [h']
    intro j
    rw [map_smul,smul_eq_mul,he]
    rcases (show M.v x (c x) j - w (c x) j = 0 ∨ M.v x (c x) j - w (c x) j = s
      from hb x j) with h'|h' <;> rw [h'] <;> rcases hs with h''|h'' <;> simp [h'']
  choose p hp ep using hreal
  have hc' (x : Top F S) : P.part (p x) = c x := by
    by_contra hn
    have hu : A.ev F (p x) (P.pick (c x) (A.unitVec F)) = 0 := by
      rw [ev_apply,P.at_pick _ _ (hp x),if_neg hn]
    have hh : A.ev F (p x) (A.unitVec F) = 1 := A.at_unit (hp x)
    have hid : P.pick (c x) (P.pick (c x) (A.unitVec F)) = P.pick (c x) (A.unitVec F) := by
      apply Subtype.ext
      funext i
      rw [← at_mem i.property,← at_mem i.property,P.at_pick _ _ i.property,
        P.at_pick _ _ i.property]
      split <;> rfl
    rw [ep x] at hu hh
    change s * (A.probe F x (P.pick _ (P.pick _ _)) -
      A.probe F (y (c x)) (P.pick _ (P.pick _ _))) = 0 at hu
    rw [hid] at hu
    exact zero_ne_one (hu.symm.trans hh)
  have hsum (x : Top F S) (u : A.Space F) :
      A.probe F x u = (∑ i, P.coord (y i) i u) + s * A.ev F (p x) u := by
    have hdiff (i) (hi : i ≠ c x) : P.coord x i = P.coord (y i) i := by
      have hh := hy i
      apply H.separates
      intro j
      change M.v x i j = M.v (y i) i j
      rw [show M.v x i = w i from hout _ i hi,show M.v (y i) i = w i from hout _ i hh]
    rw [← P.sum_coord,_root_.sum_apply,← sub_eq_iff_eq_add']
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single (c x)]
    · rw [ep x]
      change d x u = s * (s * d x u)
      rcases hs with h'|h' <;> simp [h']
    · intro i _ hi
      rw [hdiff i hi,sub_self]
    simp
  refine ⟨s,p,hs,hp,?_,?_⟩
  · rw [show (fun x => P.part (p x)) = c from funext hc']; exact ho
  intro u hu x z
  rw [← probe_diff hc hr h x z hu,_root_.sub_apply,hsum,hsum]
  rw [ev_apply,ev_apply,at_rep (hp x),at_rep (hp z)]
  ring
#print axioms orientation
end Partition
end Winter.Cloud
