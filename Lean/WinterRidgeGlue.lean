import WinterPotentialSplit
import WinterGluedRidges

/-! A cut in the ridge incidence graph reconstructs a free sum
of the whole two-level polytope. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S B F C : Finset L}
  {t : StrongDual ℝ (A.Space S)} {p : L → StrongDual ℝ (A.Space F)}

def KernelCut (A : Cloud L) (S B : Finset L) (t : StrongDual ℝ (A.Space S)) : Prop :=
  ∀ u (hu : u ∈ A.V), t (A.rep S u hu) = 0 →
    ∃ v, ∃ hv : v ∈ A.V, t (A.rep S v hv) = 0 ∧
      ∀ i ∈ S, v i = if i ∈ B then u i else 0

theorem KernelCut.compl (h : A.KernelCut S B t) : A.KernelCut S (S \ B) t := by
  intro u hu he
  obtain ⟨v,hv,h0,ev⟩ := h u hu he
  refine ⟨u-v,A.V.sub_mem hu hv,?_,fun i hi => ?_⟩
  · change t (A.rep S u hu - A.rep S v hv) = 0
    rw [map_sub,he,h0,sub_self]
  by_cases hb : i ∈ B <;> simp [ev i hi,hi,hb]

theorem KernelCut.strict (h : A.KernelCut S B t) (hb : B ⊆ S)
    (hp : ∀ w (hw : w ∈ A.V), (∀ i ∈ S, 0 ≤ w i) → (∃ i ∈ S, 0 < w i) →
      0 < t (A.rep S w hw))
    (ht : 0 < t (A.unitVec S))
    (w) (hw : w ∈ A.V) (hw0 : ∀ i ∈ B, 0 ≤ w i) (hw1 : ∃ i ∈ B, 0 < w i) :
    0 < (t (A.unitVec S))⁻¹ * t (A.rep S w hw) := by
  by_contra! hn
  let a := (t (A.unitVec S))⁻¹ * t (A.rep S w hw)
  have hv := A.V.sub_mem hw (A.V.smul_mem a A.unit)
  have e : t (A.rep S (w - a • 1) hv) = 0 := by
    change t (A.rep S w hw - a • A.unitVec S) = 0
    rw [map_sub,map_smul,smul_eq_mul]
    unfold a
    rw [mul_comm _ (t (A.unitVec S)),← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul,sub_self]
  obtain ⟨u,hu,h0,eu⟩ := h _ hv e
  have ha : a ≤ 0 := hn
  apply h0.not_gt
  apply hp u hu
  · intro i hi
    rw [eu i hi]
    split
    · rename_i hi'
      simpa using sub_nonneg.mpr (ha.trans (hw0 i hi'))
    exact le_rfl
  obtain ⟨i,hi,hi'⟩ := hw1
  refine ⟨i,hb hi,?_⟩
  rw [eu i (hb hi),if_pos hi]
  simpa using sub_pos.mpr (ha.trans_lt hi')

theorem RespectsRidges.glued (h : A.RespectsRidges S F C) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (hr : A.Reached F) (hn : 1 < F.card)
    (hc : C.Nonempty) (hs : C ⊂ S \ F) :
    ∃ c, A.Glued S (A.Side S F C) (S \ A.Side S F C) c := by
  obtain ⟨x,hx⟩ := hc
  obtain ⟨y,hy,hyc⟩ := Finset.not_subset.mp hs.2
  have hys := (Finset.mem_sdiff.mp hy).1
  have hb : A.Side S F C ⊆ S := Finset.union_subset
    ((Finset.filter_subset _ F).trans hf.1.1) (hs.1.trans Finset.sdiff_subset)
  have hyn : y ∉ A.Side S F C := by
    intro he
    rcases Finset.mem_union.mp he with he|he
    · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mp he).1
    exact hyc he
  obtain ⟨t,p,d⟩ := h.potential ht hf (h.bottom_cut ht hf hr hn) (hs.1 hx) hy hx hyc
  have pos (w) (hw : w ∈ A.V) := d.strict ht hf hr hn hw
  have ht1 : 0 < t (A.unitVec S) :=
    pos _ A.unit (fun _ _ => zero_le_one) ⟨y,hys,zero_lt_one⟩
  have hk : A.KernelCut S (A.Side S F C) t :=
    fun _ hu he => d.split_kernel ht hf hr hn h hs.1 hu he
  refine ⟨(t (A.unitVec S))⁻¹ • t,⟨x,Finset.mem_union_right _ hx⟩,
    ⟨y,Finset.mem_sdiff.mpr ⟨hys,hyn⟩⟩,Finset.disjoint_left.mpr
      (fun i hi hi' => (Finset.mem_sdiff.mp hi').2 hi),
    Finset.union_sdiff_of_subset hb,?_,?_,hk.strict hb pos ht1,
    hk.compl.strict Finset.sdiff_subset pos ht1⟩
  · exact inv_mul_cancel₀ ht1.ne'
  intro u hu v hv e
  exact d.patch ht hf hr hn h hs.1 hu hv (mul_left_cancel₀ (inv_ne_zero ht1.ne') e)

#print axioms KernelCut.strict
#print axioms RespectsRidges.glued
end Winter.Cloud
