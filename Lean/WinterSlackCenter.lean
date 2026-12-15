import WinterDisjointNorm
import WinterFirstLinear

/-! A common value of all normalized facet slacks produces a canonical
family of positive functionals on the value space of each facet. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F T : Finset L} {x y z : L} {r : ℝ}

structure CommonSlackCenter (A : Cloud L) (S : Finset L)
    (c : StrongDual ℝ (A.Space S)) (r : ℝ) : Prop where
  one : c (A.unitVec S) = 1
  positive : ∀ w : A.Space S, (∀ i ∈ S, 0 ≤ A.valAt S i w) → 0 ≤ c w
  normalized : ∀ ⦃G⦄, A.MaxFace G S → ∀ u (hu : u ∈ A.V),
    (∀ i ∈ G, u i = 0) → (∀ i ∈ S, i ∉ G → u i = 1) → r * c (A.rep S u hu) = 1

theorem binary_axis (hf : A.MaxFace F S) (hx : x ∈ S \ F)
    {g : Func L} (hg : g ∈ A.V) (h0 : ∀ i ∈ F, g i = 0) (h1 : g x = 1) :
    A.axis S F = A.slack F S x • A.rep S g hg := by
  obtain ⟨d,he⟩ := kernel_line hf (u := A.rep S g hg)
    (fun _ hi => (at_rep (hf.1.1 hi) hg).trans (h0 _ hi))
  rw [← axis_eq hf] at he
  have ha := (Finset.mem_sdiff.mp hx).1
  have e := congrArg (A.valAt S x) he
  rw [at_rep ha,h1,map_smul,smul_eq_mul,at_axis hf ha,mul_comm] at e
  rw [he,smul_smul,← e,one_smul]

def offState (A : Cloud L) (F : Finset L) (c : StrongDual ℝ (A.Space S)) (r : ℝ) (z : L) :
    StrongDual ℝ (A.Space F) :=
  ((r • c.toLinearMap - A.valAt S z).comp
    ((A.restriction S).rangeRestrict.comp (A.prolong F))).toContinuousLinearMap

variable {c : StrongDual ℝ (A.Space S)}

theorem CommonSlackCenter.axis_value (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S) (hz : z ∈ S \ F) :
    r * c (A.axis S F) = A.slack F S z := by
  obtain ⟨g,hg,h0,h1⟩ := ht hf
  have hh := hc.normalized hf g hg h0 h1
  rw [binary_axis hf hz hg h0 (h1 _ (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2),
    map_smul,smul_eq_mul,mul_left_comm,hh,mul_one]

theorem CommonSlackCenter.off_apply (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S) (hz : z ∈ S \ F)
    {u : Func L} (hu : u ∈ A.V) :
    A.offState F c r z (A.rep F u hu) = r * c (A.rep S u hu) - u z := by
  let k := r • c.toLinearMap - A.valAt S z
  let g := A.prolong F (A.rep F u hu)
  have hk : k (A.axis S F) = 0 := by
    change r * c (A.axis S F) - A.valAt S z (A.axis S F) = 0
    rw [at_axis hf (Finset.mem_sdiff.mp hz).1,hc.axis_value ht hf hz,sub_self]
  have he (i) (hi : i ∈ F) :
      A.valAt S i (A.rep S g.val g.property - A.rep S u hu) = 0 := by
    rw [map_sub,at_rep (hf.1.1 hi),at_rep (hf.1.1 hi)]
    unfold g
    rw [prolong_val _ _ _ _ hi,at_rep hi,sub_self]
  obtain ⟨d,e⟩ := kernel_line hf he
  rw [← axis_eq hf] at e
  have h := congrArg k e
  rw [map_sub,map_smul,hk,smul_zero] at h
  change k (A.rep S g.val g.property) = _
  rw [sub_eq_zero.mp h]
  change r * c (A.rep S u hu) - A.valAt S z (A.rep S u hu) = _
  rw [at_rep (Finset.mem_sdiff.mp hz).1]

theorem CommonSlackCenter.off_mass (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S) (hz : z ∈ S \ F) :
    A.offState F c r z (A.unitVec F) = r - 1 := by
  have hm := hc.off_apply ht hf hz A.unit
  change A.offState F c r z (A.unitVec F) = r * c (A.unitVec S) - 1 at hm
  rwa [hc.one,mul_one] at hm

theorem CommonSlackCenter.off_diff (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S) (hx : x ∈ S \ F) (hy : y ∈ S \ F) :
    A.offState F c r y - A.offState F c r x = A.probe F x - A.probe F y := by
  ext v
  obtain ⟨u,hu,rfl⟩ := has_rep v
  rw [ht.delta hf hx hy hu,sub_apply,hc.off_apply ht hf hx,hc.off_apply ht hf hy]
  ring

theorem CommonSlackCenter.off_row (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S) (hT : A.MaxFace T F)
    {G : Finset L} (hG : A.MaxFace G S) (he : ∀ i ∈ F, i ∈ G ↔ i ∈ T)
    (hz : z ∈ S \ F) :
    0 ≤ A.offState F c r z (A.axis F T) ∧
      (A.offState F c r z (A.axis F T) ≠ 0 ↔ z ∈ G) := by
  obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr hT.2.1.2
  obtain ⟨hi',hn⟩ := Finset.mem_sdiff.mp hi
  have hp := (A.sl hT).2.2 i hi' hn
  obtain ⟨g,hg,h0,h1⟩ := ht hG
  have hm (j) (hj : j ∈ T) := h0 _ ((he _ (hT.1.1 hj)).mpr hj)
  have hgm := h1 i (hf.1.1 hi') (mt (he i hi').mp hn)
  rw [binary_axis hT hi hg hm hgm,map_smul,smul_eq_mul,
    hc.off_apply ht hf hz,hc.normalized hG g hg h0 h1]
  by_cases h : z ∈ G
  · rw [h0 _ h,sub_zero,mul_one]
    exact ⟨hp.le,iff_of_true hp.ne' h⟩
  simp [h1 z (Finset.mem_sdiff.mp hz).1 h,h]

theorem CommonSlackCenter.off_nonneg (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S) (hz : z ∈ S \ F)
    (T : Finset L) (hT : A.MaxFace T F) : 0 ≤ A.offState F c r z (A.axis F T) := by
  obtain ⟨G,hG,he⟩ := hf.1.lift_facet hT
  exact (hc.off_row ht hf hT hG he hz).1

#print axioms CommonSlackCenter.off_apply
#print axioms CommonSlackCenter.off_mass
#print axioms CommonSlackCenter.off_diff
#print axioms CommonSlackCenter.off_row
end Winter.Cloud
