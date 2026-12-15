import WinterPotential

/-! The common functional is strictly positive on nonzero positive
affine values. Opposite classes give the exact dual distance. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F C : Finset L} {x y z : L}
  {t : StrongDual ℝ (A.Space S)} {p : L → StrongDual ℝ (A.Space F)}

theorem Potential.sum_bound (d : A.Potential S F t p) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (hr : A.Reached F) (hn : 1 < F.card)
    {u : Func L} (hu : u ∈ A.V) (hp : ∀ i ∈ F, 0 ≤ u i) (hx : x ∈ F) :
    u x ≤ ∑ z ∈ S \ F, p z (A.rep F u hu) := by
  let q := (∑ z ∈ S \ F, p z) - A.ev F x
  have hq (R) (hR : A.MaxFace R F) : 0 ≤ q (A.axis F R) := by
    obtain ⟨r,w⟩ := ht.wall hf hR
    obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr hR.2.1.2
    obtain ⟨hif,hir⟩ := Finset.mem_sdiff.mp hi
    rw [binary_axis hR hi w.coord.1 w.zero (w.one _ hif hir),map_smul,smul_eq_mul]
    apply mul_nonneg ((A.sl hR).2.2 _ hif hir).le
    obtain ⟨a,ha,ha0⟩ := w.hits
    unfold q
    rw [sub_apply,sum_apply,ev_apply,at_rep hx]
    have he (z) (hz : z ∈ S \ F) : 0 ≤ p z (A.rep F r w.coord.1) := by
      rw [d.row hz w]
      exact sub_nonneg.mpr (w.coord.effect z (Finset.mem_sdiff.mp hz).1).2
    exact sub_nonneg.mpr (le_trans (by rw [d.row ha w,ha0,sub_zero]
                                       exact (w.coord.effect _ (hf.1.1 hx)).2)
      (Finset.single_le_sum he ha))
  have h := positive_eval hr hn q hq (A.rep F u hu) (by
    intro i hi
    rw [ev_apply,at_rep hi]
    exact hp i hi)
  unfold q at h
  rwa [sub_apply,sum_apply,ev_apply,at_rep hx,sub_nonneg] at h

theorem Potential.strict (d : A.Potential S F t p) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (hr : A.Reached F) (hn : 1 < F.card)
    {u : Func L} (hu : u ∈ A.V) (hp : ∀ i ∈ S, 0 ≤ u i)
    (he : ∃ i ∈ S, 0 < u i) : 0 < t (A.rep S u hu) := by
  obtain ⟨i,hi,hip⟩ := he
  by_cases hif : i ∈ F
  · by_contra! hc
    have h := d.sum_bound ht hf hr hn hu (fun j hj => hp _ (hf.1.1 hj)) hif
    apply hip.not_ge
    refine h.trans (Finset.sum_nonpos ?_)
    intro z hz
    linarith [d.split z hz u hu,hp z (Finset.mem_sdiff.mp hz).1]
  have ht' := Finset.mem_sdiff.mpr ⟨hi,hif⟩
  rw [d.split i ht' u hu]
  exact add_pos_of_pos_of_nonneg hip (positive_eval hr hn _ (d.nonneg ht hf ht') _
    (fun j hj => by rw [ev_apply,at_rep hj]; exact hp j (hf.1.1 hj)))

theorem Potential.separated_norm (d : A.Potential S F t p) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (hr : A.Reached F) (hn : 1 < F.card)
    (h : A.RespectsRidges S F C) (hx : x ∈ S \ F) (hy : y ∈ S \ F)
    (hxc : x ∈ C) (hyc : y ∉ C) :
    ‖A.probe F x - A.probe F y‖ = 2 * (t (A.unitVec S) - 1) := by
  have dis (R) (hR : A.MaxFace R F) :
      p y (A.axis F R) = 0 ∨ p x (A.axis F R) = 0 := by
    obtain ⟨r,w⟩ := ht.wall hf hR
    obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr hR.2.1.2
    obtain ⟨hif,hir⟩ := Finset.mem_sdiff.mp hi
    rw [binary_axis hR hi w.coord.1 w.zero (w.one _ hif hir),map_smul,map_smul,
      d.row hy w,d.row hx w]
    rcases w.coord.2 x (Finset.mem_sdiff.mp hx).1 with e|e
    · have f := h.one w hy (iff_of_true ⟨x,hx,hxc,e⟩ hyc)
      exact .inl (by simp [f])
    exact .inr (by simp [e])
  rw [← d.diff ht hf hx hy,disjoint_norm hr hn _ _ (d.nonneg ht hf hy)
    (d.nonneg ht hf hx) dis,d.mass hx,d.mass hy,two_mul]

#print axioms Potential.sum_bound
#print axioms Potential.strict
#print axioms Potential.separated_norm
end Winter.Cloud
