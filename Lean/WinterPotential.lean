import WinterBottomCut
import WinterSpecialSimplex

/-! A compatible top partition defines a single functional that takes
value one on the height and on every normalized ridge lift. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F C B R : Finset L} {x y z : L} {r : Func L}

def Cut.project (h : A.Cut B F) : A.Space F →ₗ[ℝ] A.Space F :=
  let m : A.Space F →ₗ[ℝ] (F → ℝ) :=
    LinearMap.pi fun i => if i.val ∈ B then A.valAt F i else 0
  m.codRestrict (A.Space F) (by
    intro v
    obtain ⟨u,hu,rfl⟩ := has_rep v
    obtain ⟨w,hw,e⟩ := h _ hu
    refine ⟨⟨w,hw⟩,?_⟩
    funext i
    change w i = _
    rw [e i i.property]
    simp only [m,LinearMap.pi_apply]
    split
    · exact (at_rep i.property hu).symm
    rfl)

theorem Cut.at_project (h : A.Cut B F) (v : A.Space F) {i : L} (hi : i ∈ F) :
    A.valAt F i (h.project v) = if i ∈ B then A.valAt F i v else 0 := by
  rw [at_mem hi]
  simp only [Cut.project,LinearMap.codRestrict_apply,LinearMap.pi_apply]
  split <;> rfl

theorem RespectsRidges.mask_row (h : A.RespectsRidges S F C) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (m : A.Cut (A.Bottom S F C) F) (w : A.Wall S F R r) :
    m.project (A.rep F r w.coord.1) =
    if Colored S F C r then A.rep F r w.coord.1 else 0 := by
  apply Subtype.ext
  funext i
  rw [← at_mem i.property,← at_mem i.property,m.at_project _ i.property,at_rep i.property]
  by_cases hi : i.val ∈ R
  · split_ifs <;> simp [at_rep i.property,w.zero i hi]
  simp only [h.support ht hf w i.property hi]
  split <;> simp [at_rep i.property]

theorem RespectsRidges.one (h : A.RespectsRidges S F C)
    (w : A.Wall S F R r) (hz : z ∈ S \ F) (hc : Colored S F C r ↔ z ∉ C) :
    r z = 1 := by
  apply (w.coord.2 _ (Finset.mem_sdiff.mp hz).1).resolve_left
  intro e
  by_cases he : z ∈ C
  · exact (hc.mp ⟨z,hz,he,e⟩) he
  obtain ⟨x,hx,hxc,h0⟩ := hc.mpr he
  exact he (h r w.coord w.row x hx z hz h0 e hxc)

structure Potential (A : Cloud L) (S F : Finset L)
    (t : StrongDual ℝ (A.Space S)) (p : L → StrongDual ℝ (A.Space F)) : Prop where
  split : ∀ z ∈ S \ F, ∀ u (hu : u ∈ A.V),
    t (A.rep S u hu) = u z + p z (A.rep F u hu)
  wall : ∀ ⦃R r⦄ (w : A.Wall S F R r), t (A.rep S r w.coord.1) = 1

theorem RespectsRidges.potential (h : A.RespectsRidges S F C) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (m : A.Cut (A.Bottom S F C) F)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F) (hxc : x ∈ C) (hyc : y ∉ C) :
    ∃ t p, A.Potential S F t p := by
  let a := ((A.probe F y - A.probe F x).toLinearMap.comp m.project).toContinuousLinearMap
  let t := (A.valAt S x + a.toLinearMap.comp (A.restrictFace hf.1.1)).toContinuousLinearMap
  let p := fun z => a + (A.probe F x - A.probe F z)
  have e (u) (hu : u ∈ A.V) : t (A.rep S u hu) = u x +
      (A.probe F y - A.probe F x) (m.project (A.rep F u hu)) := by
    have he : A.restrictFace hf.1.1 (A.rep S u hu) = A.rep F u hu :=
      Subtype.ext (funext fun i => at_rep (hf.1.1 i.property) hu)
    change A.valAt S x (A.rep S u hu) + a (A.restrictFace hf.1.1 (A.rep S u hu)) = _
    rw [at_rep (Finset.mem_sdiff.mp hx).1,he]
    rfl
  refine ⟨t,p,?_,?_⟩
  · intro z hz u hu
    rw [e]
    change u x + a (A.rep F u hu) =
      u z + (a (A.rep F u hu) + (A.probe F x - A.probe F z) (A.rep F u hu))
    rw [ht.delta hf hx hz hu]
    ring
  intro R r w
  rw [e,h.mask_row ht hf m w]
  split
  · rename_i hc
    rw [ht.delta hf hy hx w.coord.1,h.one w hy (iff_of_true hc hyc)]
    ring
  rename_i hc
  rw [map_zero,add_zero]
  exact h.one w hx (iff_of_false hc (not_not.mpr hxc))

variable {t : StrongDual ℝ (A.Space S)} {p : L → StrongDual ℝ (A.Space F)}

theorem Potential.row (d : A.Potential S F t p) (hz : z ∈ S \ F)
    (w : A.Wall S F R r) : p z (A.rep F r w.coord.1) = 1 - r z := by
  have e := d.split z hz _ w.coord.1
  rw [d.wall w] at e
  linarith

theorem Potential.mass (d : A.Potential S F t p) (hz : z ∈ S \ F) :
    p z (A.unitVec F) = t (A.unitVec S) - 1 := by
  have e : t (A.unitVec S) = 1 + p z (A.unitVec F) := d.split z hz _ A.unit
  linarith

theorem Potential.diff (d : A.Potential S F t p) (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F) : p y - p x = A.probe F x - A.probe F y := by
  ext v
  obtain ⟨u,hu,rfl⟩ := has_rep v
  rw [sub_apply,ht.delta hf hx hy hu]
  linarith [d.split x hx u hu,d.split y hy u hu]

theorem Potential.nonneg (d : A.Potential S F t p) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (hz : z ∈ S \ F) (R) (hR : A.MaxFace R F) :
    0 ≤ p z (A.axis F R) := by
  obtain ⟨r,w⟩ := ht.wall hf hR
  obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr hR.2.1.2
  obtain ⟨hif,hir⟩ := Finset.mem_sdiff.mp hi
  rw [binary_axis hR hi w.coord.1 w.zero (w.one _ hif hir),map_smul,smul_eq_mul,d.row hz w]
  exact mul_nonneg ((A.sl hR).2.2 _ hif hir).le
    (sub_nonneg.mpr (w.coord.effect z (Finset.mem_sdiff.mp hz).1).2)

#print axioms RespectsRidges.potential
#print axioms Potential.diff
#print axioms Potential.nonneg
end Winter.Cloud
