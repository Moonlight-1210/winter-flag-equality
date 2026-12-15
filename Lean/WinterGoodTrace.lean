import WinterMinimalHigh
import WinterGluedFacets

/-! Within one distance class the bottom facet of the reconstructed
summand has scalar affine extension cost one. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F B D : Finset L}
  {c : StrongDual ℝ (A.Space S)}

theorem Glued.trace_cut (h : A.Glued S B D c) (ht : A.TwoLevel S) (hr : A.Reached S)
    (hf : A.MaxFace F S) : A.Cut (B ∩ F) F := by
  have hd := h.ridgeCut hf
  have e : B ∩ F = A.Bottom S F (B \ F) := by
    have he := h.recover ht hr hf
    ext i
    constructor
    · intro hi
      obtain ⟨hib,hif⟩ := Finset.mem_inter.mp hi
      rw [← he] at hib
      exact (Finset.mem_union.mp hib).resolve_right
        (fun hh => (Finset.mem_sdiff.mp hh).2 hif)
    intro hi
    have hb : i ∈ B := he ▸ (show i ∈ A.Side S F (B \ F) from Finset.mem_union_left _ hi)
    exact Finset.mem_inter.mpr ⟨hb,(Finset.mem_filter.mp hi).1⟩
  rw [e]
  exact (hd.respects ht hf).bottom_cut ht hf (.step hr hf) (hd.large ht hr hf)

theorem Glued.trace_good (h : A.Glued S B D c) (ht : A.TwoLevel S) (hr : A.Reached S)
    (hf : A.MaxFace F S)
    (hd : ∀ x ∈ B \ F, ∀ y ∈ B \ F, ‖A.probe F x - A.probe F y‖ ≤ 2) :
    A.LiftBound B (B ∩ F) 1 := by
  intro u hu hb
  obtain ⟨v,hv,ev⟩ := h.trace_cut ht hr hf u hu
  have hn : ‖A.rep F v hv‖ ≤ 1 := by
    change ‖(A.rep F v hv).val‖ ≤ 1
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [← at_mem i.property,at_rep i.property,Real.norm_eq_abs,ev i i.property]
    split
    · exact hb i (by assumption)
    simp
  obtain ⟨x,hx,hmax⟩ := (B \ F).exists_max_image u (h.omitted_left hf)
  obtain ⟨y,hy,hmin⟩ := (B \ F).exists_min_image u (h.omitted_left hf)
  have he := hd x hx y hy
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  have hf' := h.facet_left hr hf
  have e := h.two_left ht |>.equal_diff hf' hx (fun e => hxf (Finset.mem_inter.mp e).2)
    hy (fun e => hyf (Finset.mem_inter.mp e).2) hv hu (fun j hj =>
      (ev j (Finset.mem_inter.mp hj).2).trans (if_pos hj))
  have hw := (A.probe F x - A.probe F y).le_opNorm (A.rep F v hv)
  rw [ht.delta hf (Finset.mem_sdiff.mpr ⟨h.sub_left hx,hxf⟩)
    (Finset.mem_sdiff.mpr ⟨h.sub_left hy,hyf⟩) hv,e,Real.norm_eq_abs] at hw
  have hxy := (le_abs_self _).trans (hw.trans
    ((mul_le_of_le_one_right (norm_nonneg _) hn).trans he))
  obtain ⟨g,hg,h0,h1⟩ := ht hf
  refine ⟨u - ((u x + u y)/2) • g,A.V.sub_mem hu (A.V.smul_mem _ hg),
    fun i hi => by simp [h0 i (Finset.mem_inter.mp hi).2],?_⟩
  intro i hi
  by_cases hif : i ∈ F
  · simpa [h0 i hif] using hb i (Finset.mem_inter.mpr ⟨hi,hif⟩)
  have hi' := Finset.mem_sdiff.mpr ⟨hi,hif⟩
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h1 _ (h.sub_left hi) hif,mul_one,abs_le]
  constructor <;> linarith [hmin i hi',hmax i hi']

#print axioms Glued.trace_cut
#print axioms Glued.trace_good
end Winter.Cloud
