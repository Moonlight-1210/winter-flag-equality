import WinterGluedRidges

/-! In a two-level free sum the gluing point automatically has a common
normalized slack value. The argument splices two rows and enlarges their
zero set to a facet. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S B D F G T : Finset L}
  {c : StrongDual ℝ (A.Space S)}

theorem SpecialSimplex.two_le (h : A.SpecialSimplex S T) (hr : A.Reached S)
    (hs : 1 < S.card) : 2 ≤ T.card := by
  obtain ⟨x,hx⟩ := h.nonempty hr hs
  obtain ⟨u,hu,h0,hp⟩ := A.exposed _ (A.inside hr (h.subset hx))
  have he : A.Ex {x} S := by
    refine ⟨Finset.singleton_subset_iff.mpr (h.subset hx),Finset.singleton_nonempty _,u,hu,
      fun i hi => by rwa [Finset.mem_singleton.mp hi],?_⟩
    exact fun i hi hn => hp i (A.inside hr hi) (by simpa using hn)
  obtain ⟨F,hf,hxF⟩ := A.over he ⟨he.1,fun h' => hs.not_ge (by simpa using Finset.card_le_card h')⟩
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (T \ F).card by rw [h.meets hf]; norm_num)
  obtain ⟨hy,hno⟩ := Finset.mem_sdiff.mp hy
  exact Finset.one_lt_card.mpr ⟨y,hy,x,hx,fun e => hno (e.symm ▸
    Finset.singleton_subset_iff.mp hxF)⟩

namespace Glued

theorem size (h : A.Glued S B D c) : 1 < S.card := by
  obtain ⟨x,hx⟩ := h.left
  obtain ⟨y,hy⟩ := h.right
  exact Finset.one_lt_card.mpr ⟨x,h.sub_left hx,y,h.sub_right hy,
    fun e => Finset.disjoint_left.mp h.disjoint hx (e.symm ▸ hy)⟩

theorem row_pos (h : A.Glued S B D c) (ht : A.TwoLevel S) (hf : A.MaxFace F S) :
    0 < c (ht.row F) := by
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hf.2.1.2
  have hp := h.axis_pos hf
  rw [ht.row_axis hf hx,map_smul,smul_eq_mul] at hp
  exact pos_of_mul_pos_right hp
    ((A.sl hf).2.2 _ (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2).le

theorem trace_left (h : A.Glued S B D c) (ht : A.TwoLevel S) (hf : A.MaxFace F S) :
    (B ∩ F).Nonempty := by
  by_contra hn
  have hno (i) (hi : i ∈ B) : i ∉ F := fun he => hn ⟨i,Finset.mem_inter.mpr ⟨hi,he⟩⟩
  obtain ⟨u,hu,h0,h1⟩ := ht hf
  have ec := h.center_eq_left hu A.unit (fun i hi => h1 _ (h.sub_left hi) (hno _ hi))
  obtain ⟨x,hx⟩ := hf.1.2.1
  have hx' := (h.cases (hf.1.1 hx)).resolve_left (fun e => hno _ e hx)
  have he (i) (hi : i ∈ D) : 0 ≤ (1-u) i := by
    by_cases hi' : i ∈ F
    · simp [h0 i hi']
    simp [h1 i (h.sub_right hi) hi']
  have hp := h.positive_right _ (A.V.sub_mem A.unit hu) he ⟨x,hx',by simp [h0 _ hx]⟩
  change 0 < c (A.rep S 1 A.unit - A.rep S u hu) at hp
  rw [map_sub,ec,sub_self] at hp
  exact lt_irrefl _ hp

theorem row_rep (ht : A.TwoLevel S) (hf : A.MaxFace F S) {u : Func L} (hu : u ∈ A.V)
    (h0 : ∀ i ∈ F, u i = 0) (h1 : ∀ i ∈ S, i ∉ F → u i = 1) :
    A.rep S u hu = ht.row F := by
  apply Subtype.ext
  funext i
  change u i = _
  rw [← at_mem i.property,← ev_apply,ht.row_eq hf i.property]
  split
  · exact h0 _ (by assumption)
  exact h1 _ i.property (by assumption)

private theorem splice (h : A.Glued S B D c) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (hg : A.MaxFace G S) :
    ∃ w ∈ A.V, (∀ i ∈ B, w i = c (ht.row G) * (if i ∈ F then 0 else 1)) ∧
      ∀ i ∈ D, w i = c (ht.row F) * (if i ∈ G then 0 else 1) := by
  obtain ⟨u,hu,u0,u1⟩ := ht hf
  obtain ⟨v,hv,v0,v1⟩ := ht hg
  have h1 := A.V.smul_mem (c (ht.row G)) hu
  have h2 := A.V.smul_mem (c (ht.row F)) hv
  have eq : c (A.rep S _ h1) = c (A.rep S _ h2) := by
    change c (c (ht.row G) • A.rep S u hu) = c (c (ht.row F) • A.rep S v hv)
    rw [row_rep ht hf hu u0 u1,row_rep ht hg hv v0 v1,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,mul_comm]
  obtain ⟨w,hw,hb,hd⟩ := h.glue _ h1 _ h2 eq
  refine ⟨w,hw,?_,?_⟩
  · intro i hi
    rw [hb _ hi,Pi.smul_apply,smul_eq_mul]
    split
    · rw [u0 _ (by assumption)]
    rw [u1 _ (h.sub_left hi) (by assumption)]
  intro i hi
  rw [hd _ hi,Pi.smul_apply,smul_eq_mul]
  split
  · rw [v0 _ (by assumption)]
  rw [v1 _ (h.sub_right hi) (by assumption)]

theorem mixed_facet (h : A.Glued S B D c) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (hg : A.MaxFace G S) :
    ∃ H, A.MaxFace H S ∧ (∀ i ∈ B, i ∈ F → i ∈ H) ∧ ∀ i ∈ D, i ∈ G → i ∈ H := by
  obtain ⟨w,hw,hb,hd⟩ := h.splice ht hf hg
  have hp (i) (hi : i ∈ S) : 0 ≤ w i := by
    rcases h.cases hi with hj|hj
    · rw [hb i hj]
      exact mul_nonneg (h.row_pos ht hg).le (by split <;> norm_num)
    rw [hd i hj]
    exact mul_nonneg (h.row_pos ht hf).le (by split <;> norm_num)
  obtain ⟨x,hx⟩ := h.trace_left ht hf
  obtain ⟨hx,hxf⟩ := Finset.mem_inter.mp hx
  obtain ⟨y,hy⟩ := h.omitted_left hf
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  have he := A.zeros hw hp (h.sub_left hx) (by simp [hb _ hx,hxf])
  obtain ⟨H,hH,hsub,_⟩ := he.over_avoiding (h.sub_left hy) (fun e =>
    (h.row_pos ht hg).ne' (by simpa [hb _ hy,hyf] using (Finset.mem_filter.mp e).2))
  refine ⟨H,hH,?_,?_⟩
  · intro i hi hi'
    exact hsub (Finset.mem_filter.mpr ⟨h.sub_left hi,by simp [hb _ hi,hi']⟩)
  intro i hi hi'
  exact hsub (Finset.mem_filter.mpr ⟨h.sub_right hi,by simp [hd _ hi,hi']⟩)

theorem same_of_trace (h : A.Glued S B D c) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (hg : A.MaxFace G S) (hsub : ∀ i ∈ B, i ∈ F → i ∈ G) :
    c (ht.row F) = c (ht.row G) := by
  obtain ⟨w,hw,hb,hd⟩ := h.splice ht hg hf
  have h0 (i) (hi : i ∈ F) : w i = 0 := by
    rcases h.cases (hf.1.1 hi) with hj|hj
    · simp [hb _ hj,hsub _ hj hi]
    simp [hd _ hj,hi]
  obtain ⟨k,he⟩ := kernel_line hf (u := A.rep S w hw)
    (fun _ hi => (at_rep (hf.1.1 hi) hw).trans (h0 _ hi))
  obtain ⟨x,hx⟩ := h.omitted_left hg
  obtain ⟨hx,hxg⟩ := Finset.mem_sdiff.mp hx
  have hxf := mt (hsub _ hx) hxg
  obtain ⟨y,hy⟩ := h.symm.omitted_left hf
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  rw [← axis_eq hf,ht.row_axis hf (Finset.mem_sdiff.mpr ⟨h.sub_left hx,hxf⟩)] at he
  have eq (i) (hi : i ∈ S) (hn : i ∉ F) : w i = k * A.slack F S x := by
    have e := congrArg (A.ev S i) he
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,ht.row_eq hf hi,if_neg hn,mul_one] at e
    rw [ev_apply,at_rep hi] at e
    exact e
  have e := (eq x (h.sub_left hx) hxf).trans (eq y (h.sub_right hy) hyf).symm
  simpa [hb _ hx,hxg,hd _ hy,hyf] using e

theorem common_value (h : A.Glued S B D c) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (hg : A.MaxFace G S) :
    c (ht.row F) = c (ht.row G) := by
  obtain ⟨_,hH,hb,hd⟩ := h.mixed_facet ht hf hg
  exact (h.same_of_trace ht hf hH hb).trans (h.symm.same_of_trace ht hg hH hd).symm

theorem common_center (h : A.Glued S B D c) (ht : A.TwoLevel S) (hr : A.Reached S) :
    ∃ r : ℝ, 2 ≤ r ∧ A.CommonSlackCenter S c r := by
  obtain ⟨F,hF⟩ := facet_exists hr h.size
  let r := (c (ht.row F))⁻¹
  have hc : A.CommonSlackCenter S c r := by
    rw [ht.center_iff_rows hr h.size]
    refine ⟨h.one,fun G hG => ?_⟩
    rw [h.common_value ht hG hF]
    exact inv_mul_cancel₀ (h.row_pos ht hF).ne'
  obtain ⟨T,hT,e,_⟩ := hc.special ht hr h.size
  exact ⟨r,by rw [e]; exact_mod_cast hT.two_le hr h.size,hc⟩

#print axioms common_value
#print axioms common_center
end Glued
end Winter.Cloud
