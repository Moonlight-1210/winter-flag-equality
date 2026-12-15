import WinterPotentialOrder

/-! The restriction to a color class, with zero values elsewhere,
preserves the kernel of the common functional. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F C : Finset L} {z : L}
  {t : StrongDual ℝ (A.Space S)} {p : L → StrongDual ℝ (A.Space F)}

theorem Potential.project (d : A.Potential S F t p) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (hr : A.Reached F) (hn : 1 < F.card)
    (h : A.RespectsRidges S F C) (m : A.Cut (A.Bottom S F C) F)
    (hz : z ∈ S \ F) (v : A.Space F) :
    p z (m.project v) = if z ∈ C then p z v else 0 := by
  let q := ((p z).toLinearMap.comp m.project).toContinuousLinearMap
  have e : q = if z ∈ C then p z else 0 := by
    apply dual_eq_on_axes hr hn
    intro R hR
    obtain ⟨r,w⟩ := ht.wall hf hR
    obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr hR.2.1.2
    obtain ⟨hif,hir⟩ := Finset.mem_sdiff.mp hi
    rw [binary_axis hR hi w.coord.1 w.zero (w.one _ hif hir),map_smul,map_smul]
    congr 1
    change p z (m.project (A.rep F r w.coord.1)) = _
    rw [h.mask_row ht hf m w]
    by_cases hc : Colored S F C r
    · rw [if_pos hc]
      by_cases hzc : z ∈ C
      · rw [if_pos hzc]
      rw [if_neg hzc,d.row hz w,h.one w hz (iff_of_true hc hzc),sub_self]
      rfl
    rw [if_neg hc,map_zero]
    by_cases hzc : z ∈ C
    · rw [if_pos hzc,d.row hz w,h.one w hz (iff_of_false hc (not_not.mpr hzc)),sub_self]
    rw [if_neg hzc]
    rfl
  change q v = _
  rw [e]
  split <;> rfl

def Side (A : Cloud L) (S F C : Finset L) := A.Bottom S F C ∪ C

theorem Potential.split_kernel (d : A.Potential S F t p) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (hr : A.Reached F) (hn : 1 < F.card)
    (h : A.RespectsRidges S F C) (hs : C ⊆ S \ F)
    {u : Func L} (hu : u ∈ A.V) (he : t (A.rep S u hu) = 0) :
    ∃ v, ∃ hv : v ∈ A.V, t (A.rep S v hv) = 0 ∧ ∀ i ∈ S, v i = if i ∈ A.Side S F C then u i else 0 := by
  have m := h.bottom_cut ht hf hr hn
  obtain ⟨w,hw,ew⟩ := has_rep (m.project (A.rep F u hu))
  obtain ⟨g,hg,g0,g1⟩ := ht hf
  let b := t (A.rep S w hw)
  refine ⟨w - b • g,A.V.sub_mem hw (A.V.smul_mem _ hg),?_,fun i hi => ?_⟩
  · obtain ⟨a,ha⟩ := Finset.sdiff_nonempty.mpr hf.2.1.2
    have e : A.rep F g hg = 0 := Subtype.ext (funext fun j => g0 j j.property)
    have eg := d.split a ha _ hg
    obtain ⟨ha,han⟩ := Finset.mem_sdiff.mp ha
    rw [g1 _ ha han,e,map_zero,add_zero] at eg
    change t (A.rep S w hw - b • A.rep S g hg) = 0
    rw [map_sub,map_smul,smul_eq_mul,eg,mul_one]
    exact sub_self _
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Side,Finset.mem_union]
  by_cases hif : i ∈ F
  · have hic : i ∉ C := fun hc => (Finset.mem_sdiff.mp (hs hc)).2 hif
    rw [g0 _ hif,mul_zero,sub_zero,← at_rep hif hw,ew,m.at_project _ hif,at_rep hif hu]
    simp [hic]
  have hib : i ∉ A.Bottom S F C := fun hb => hif (Finset.mem_filter.mp hb).1
  have hz := Finset.mem_sdiff.mpr ⟨hi,hif⟩
  have eq := d.split i hz _ hw
  rw [ew,d.project ht hf hr hn h m hz] at eq
  unfold b
  rw [g1 i hi hif,mul_one,eq]
  by_cases hc : i ∈ C
  · simp only [hc,if_true,or_true]
    linarith [d.split i hz _ hu]
  simp [hib,hc]

theorem Potential.patch (d : A.Potential S F t p) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (hr : A.Reached F) (hn : 1 < F.card)
    (h : A.RespectsRidges S F C) (hs : C ⊆ S \ F)
    {u v : Func L} (hu : u ∈ A.V) (hv : v ∈ A.V)
    (he : t (A.rep S u hu) = t (A.rep S v hv)) :
    ∃ w ∈ A.V, (∀ i ∈ A.Side S F C, w i = u i) ∧ ∀ i ∈ S \ A.Side S F C, w i = v i := by
  have hb : A.Side S F C ⊆ S := Finset.union_subset
    ((Finset.filter_subset _ F).trans hf.1.1) (hs.trans Finset.sdiff_subset)
  have hw := A.V.sub_mem hu hv
  have eh : t (A.rep S (u-v) hw) = 0 := by
    change t (A.rep S u hu - A.rep S v hv) = 0
    rw [map_sub,he,sub_self]
  obtain ⟨f,hf',_,ef⟩ := d.split_kernel ht hf hr hn h hs hw eh
  refine ⟨f+v,A.V.add_mem hf' hv,?_,?_⟩
  · intro i hi
    simp [ef i (hb hi),hi]
  intro i hi
  obtain ⟨hi,hn'⟩ := Finset.mem_sdiff.mp hi
  simp [ef i hi,hn']

#print axioms Potential.project
#print axioms Potential.split_kernel
#print axioms Potential.patch
end Winter.Cloud
