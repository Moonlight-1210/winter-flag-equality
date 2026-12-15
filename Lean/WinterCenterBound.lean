import WinterSpecialSimplex

/-! An upper bound at every facet in terms of a common slack value, and
equality whenever two opposite-layer vertices share no ridge neighbor. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F : Finset L} {x y z : L} {r : ℝ}
  {c : StrongDual ℝ (A.Space S)}

def RidgeSeparated (A : Cloud L) (S F : Finset L) (x y : L) : Prop :=
  ∀ ⦃T G⦄, A.MaxFace T F → A.MaxFace G S →
    (∀ i ∈ F, i ∈ G ↔ i ∈ T) → x ∈ G → y ∈ G → False

theorem CommonSlackCenter.off_bound (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hr : A.Reached S) (hf : A.MaxFace F S)
    (ha : 1 ≤ r) (hz : z ∈ S \ F)
    (v : A.Space F) (hv : ∀ i : F, |v.val i| ≤ 1) :
    |A.offState F c r z v| ≤ r-1 := by
  rcases lt_or_ge 1 F.card with hn|hn
  · have hu : ‖v‖ ≤ 1 := by
      change ‖v.val‖ ≤ 1
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun i => by rw [Real.norm_eq_abs]; exact hv i
    exact (positive_dual_bound (.step hr hf) hn _ (hc.off_nonneg ht hf hz) _ hu).trans_eq
      (hc.off_mass ht hf hz)
  obtain ⟨i,hi⟩ := hf.1.2.1
  let j : F := ⟨i,hi⟩
  have e : v = v.val j • A.unitVec F := by
    apply Subtype.ext
    funext k
    have he : k = j := Subtype.ext (Finset.card_le_one.mp hn _ k.property _ j.property)
    rw [← at_mem k.property,← at_mem k.property,map_smul,A.at_unit k.property,smul_eq_mul,mul_one,← he]
    exact at_mem k.property _
  rw [e,map_smul,smul_eq_mul,hc.off_mass ht hf hz,abs_mul,abs_of_nonneg (sub_nonneg.mpr ha)]
  exact mul_le_of_le_one_left (sub_nonneg.mpr ha) (hv _)

theorem CommonSlackCenter.section (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hr : A.Reached S) (hf : A.MaxFace F S) (ha : 2 ≤ r) :
    A.SectionBound S F (r-1) := by
  obtain ⟨g,hg,h0,h1⟩ := ht hf
  let J := (A.restriction S).rangeRestrict.comp (A.prolong F)
  let B := r • c.toLinearMap.comp J
  let R := A.V.subtype.comp (A.prolong F) - B.smulRight g
  have e (v) (i) : R v i = (A.prolong F v).val i - r * c (J v) * g i := rfl
  refine ⟨R,fun v => A.V.sub_mem (A.prolong F v).property (A.V.smul_mem _ hg),?_,?_⟩
  · intro v i
    rw [e,h0 i i.property,mul_zero,sub_zero,prolong_val _ _ _ _ i.property,at_mem i.property]
  intro v hv z hz
  by_cases he : z ∈ F
  · rw [e,h0 _ he,mul_zero,sub_zero,prolong_val _ _ _ _ he,at_mem he]
    exact (hv _).trans (by linarith)
  have hz' := Finset.mem_sdiff.mpr ⟨hz,he⟩
  have hh : R v z = -A.offState F c r z v := by
    rw [e,h1 _ hz he,mul_one]
    change (A.prolong F v).val z - r*c (J v) = -(r*c (J v) - A.valAt S z (J v))
    rw [neg_sub,at_mem hz]
    rfl
  rw [hh,abs_neg]
  exact hc.off_bound ht hr hf (by linarith) hz' v hv

theorem CommonSlackCenter.ridge_norm (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hr : A.Reached S) (hf : A.MaxFace F S)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F) (hne : x ≠ y)
    (hd : A.RidgeSeparated S F x y) : ‖A.probe F x - A.probe F y‖ = 2*(r-1) := by
  have hn : 1 < F.card := by
    by_contra! hn
    obtain ⟨i,hi⟩ := hf.1.2.1
    obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨u,hu,h0,h1⟩ := A.exposed x (A.inside hr hx)
    have e (j) (hj : j ∈ F) : u j = (u i • (1 : Func L)) j := by
      rw [Finset.card_le_one.mp hn j hj i hi,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
    have hh := ht.equal_diff hf hx hxf hy hyf hu (A.V.smul_mem _ A.unit) e
    simp at hh
    linarith [h1 y (A.inside hr hy) hne.symm]
  have disj (T) (hT : A.MaxFace T F) :
      A.offState F c r y (A.axis F T) = 0 ∨ A.offState F c r x (A.axis F T) = 0 := by
    obtain ⟨G,hG,e⟩ := hf.1.lift_facet hT
    by_contra! hh
    exact hd hT hG e ((hc.off_row ht hf hT hG e hx).2.mp hh.2)
      ((hc.off_row ht hf hT hG e hy).2.mp hh.1)
  rw [← hc.off_diff ht hf hx hy,disjoint_norm (.step hr hf) hn _ _
    (hc.off_nonneg ht hf hy) (hc.off_nonneg ht hf hx) disj,
    hc.off_mass ht hf hy,hc.off_mass ht hf hx]
  ring

theorem CommonSlackCenter.ridge_cost (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hr : A.Reached S) (hf : A.MaxFace F S) (ha : 2 ≤ r)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F) (hne : x ≠ y)
    (hd : A.RidgeSeparated S F x y) (a : ℝ) :
    (A.LiftBound S F a ↔ r-1 ≤ a) ∧ (A.SectionBound S F a ↔ r-1 ≤ a) := by
  have lo (h : A.LiftBound S F a) : r-1 ≤ a := by
    have h' := (h.pair ht hf hx hy).2
    rw [hc.ridge_norm ht hr hf hx hy hne hd] at h'
    linarith
  have hi (h : r-1 ≤ a) : A.SectionBound S F a := by
    obtain ⟨R,hm,he,hb⟩ := hc.section ht hr hf ha
    exact ⟨R,hm,he,fun v hv z hz => (hb v hv z hz).trans h⟩
  exact ⟨⟨lo,fun h => (hi h).scalar⟩,⟨fun h => lo h.scalar,hi⟩⟩

#print axioms CommonSlackCenter.section
#print axioms CommonSlackCenter.ridge_norm
#print axioms CommonSlackCenter.ridge_cost
end Winter.Cloud
