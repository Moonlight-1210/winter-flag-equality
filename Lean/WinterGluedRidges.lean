import WinterGlued
import WinterRidgeLoss

/-! In a free sum any two omitted vertices from different blocks are
ridge separated. This part uses no two-level or common slack assumption. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud.Glued
variable {L : Type*} {A : Cloud L} {S B D F : Finset L} {x y : L} {r : ℝ}
  {c : StrongDual ℝ (A.Space S)}

theorem symm (h : A.Glued S B D c) : A.Glued S D B c := by
  refine ⟨h.right,h.left,h.disjoint.symm,(Finset.union_comm _ _).trans h.union,
    h.one,?_,h.positive_right,h.positive_left⟩
  intro u hu v hv he
  obtain ⟨w,hw,hb,hd⟩ := h.glue v hv u hu he.symm
  exact ⟨w,hw,hd,hb⟩

theorem sub_left (h : A.Glued S B D c) : B ⊆ S :=
  Finset.subset_union_left.trans_eq h.union

theorem sub_right (h : A.Glued S B D c) : D ⊆ S := h.symm.sub_left

theorem cases (h : A.Glued S B D c) (hx : x ∈ S) : x ∈ B ∨ x ∈ D :=
  Finset.mem_union.mp (show x ∈ B ∪ D by rwa [h.union])

theorem center_eq_left (h : A.Glued S B D c) {u v : Func L}
    (hu : u ∈ A.V) (hv : v ∈ A.V) (he : ∀ i ∈ B, u i = v i) :
    c (A.rep S u hu) = c (A.rep S v hv) := by
  let t := c (A.rep S u hu) - c (A.rep S v hv)
  have hw := A.V.sub_mem A.unit (A.V.smul_mem t⁻¹ (A.V.sub_mem hu hv))
  have e (i) (hi : i ∈ B) : (1 - t⁻¹ • (u-v)) i = 1 := by simp [he i hi]
  obtain ⟨i,hi⟩ := h.left
  have hp := h.positive_left _ hw (fun j hj => (e _ hj).symm ▸ zero_le_one)
    ⟨i,hi,(e i hi).symm ▸ zero_lt_one⟩
  change 0 < c (A.unitVec S - t⁻¹ • (A.rep S u hu - A.rep S v hv)) at hp
  rw [map_sub,map_smul,map_sub,h.one,smul_eq_mul] at hp
  by_contra hn
  have hne : t ≠ 0 := sub_ne_zero.mpr hn
  change 0 < 1 - t⁻¹ * t at hp
  rw [inv_mul_cancel₀ hne,sub_self] at hp
  exact lt_irrefl _ hp

theorem axis_pos (h : A.Glued S B D c) (hf : A.MaxFace F S) :
    0 < c (A.axis S F) := by
  obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr hf.2.1.2
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  have hp := (A.sl hf).2.2 i hi hn
  have nn (j) (hj : j ∈ S) : 0 ≤ A.slack F S j :=
    if e : j ∈ F then ((A.sl hf).2.1 _ e).ge else ((A.sl hf).2.2 _ hj e).le
  rw [axis_eq hf]
  rcases h.cases hi with hb|hd
  · exact h.positive_left _ (A.sl hf).1 (fun _ hj => nn _ (h.sub_left hj)) ⟨i,hb,hp⟩
  exact h.positive_right _ (A.sl hf).1 (fun _ hj => nn _ (h.sub_right hj)) ⟨i,hd,hp⟩

theorem omitted_left (h : A.Glued S B D c) (hf : A.MaxFace F S) : (B \ F).Nonempty := by
  apply Finset.sdiff_nonempty.mpr
  intro hsub
  have eq := h.center_eq_left (A.sl hf).1 A.V.zero_mem
    (fun i hi => (A.sl hf).2.1 _ (hsub hi))
  have hp := h.axis_pos hf
  rw [axis_eq hf] at hp
  change c (direction hf) = c 0 at eq
  rw [eq,map_zero] at hp
  exact lt_irrefl _ hp

theorem ridge_separated (h : A.Glued S B D c) (hf : A.MaxFace F S)
    (hx : x ∈ B \ F) (hy : y ∈ D \ F) : A.RidgeSeparated S F x y := by
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  intro T G hT hG he hxg hyg
  have hsub : T ⊆ G := fun j hj => (he j (hT.1.1 hj)).mpr hj
  have hq := (hT.1.trans hf.1).restrict hsub hG.1.1
  have hi : A.MaxFace T G := by
    refine ⟨hq,⟨hsub,fun hh => hxf (hT.1.1 (hh hxg))⟩,?_⟩
    intro J hj hij hjg
    by_contra hne
    have := hj.rank_strict hjg.2
    have := (hq.restrict hij hj.1).rank_strict hne
    have := rank_facet hf
    have := rank_facet hT
    have := rank_facet hG
    omega
  let a := c (A.axis S F)
  let b := c (A.axis S G)
  have h1 := A.V.smul_mem b (A.sl hf).1
  have h2 := A.V.smul_mem a (A.sl hG).1
  have eq : c (A.rep S _ h1) = c (A.rep S _ h2) := by
    change c (b • direction hf) = c (a • direction hG)
    rw [← axis_eq hf,← axis_eq hG,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact mul_comm b a
  obtain ⟨w,hw,hb,hd⟩ := h.glue _ h1 _ h2 eq
  have ew (i) (hit : i ∈ T) : w i = 0 := by
    rcases h.cases (hf.1.1 (hT.1.1 hit)) with hit'|hit'
    · simp [hb _ hit',(A.sl hf).2.1 _ (hT.1.1 hit)]
    simp [hd _ hit',(A.sl hG).2.1 _ (hsub hit)]
  obtain ⟨k,hk⟩ := A.proportional hi hw ew
  have hky := hk y hyg
  rw [hd _ hy,Pi.smul_apply,(A.sl hG).2.1 _ hyg,smul_zero] at hky
  have hk0 := (mul_eq_zero.mp hky.symm).resolve_right
    ((A.sl hi).2.2 _ hyg (fun e => hyf (hT.1.1 e))).ne'
  have hkx := hk x hxg
  rw [hb _ hx,Pi.smul_apply,smul_eq_mul,hk0,zero_mul] at hkx
  exact (mul_pos (h.axis_pos hG) ((A.sl hf).2.2 x (h.sub_left hx) hxf)).ne' hkx

theorem ridge_pair (h : A.Glued S B D c) (hf : A.MaxFace F S) :
    ∃ x ∈ B \ F, ∃ y ∈ D \ F, x ≠ y ∧ A.RidgeSeparated S F x y := by
  obtain ⟨x,hx⟩ := h.omitted_left hf
  obtain ⟨y,hy⟩ := h.symm.omitted_left hf
  refine ⟨x,hx,y,hy,?_,h.ridge_separated hf hx hy⟩
  rintro rfl
  exact Finset.disjoint_left.mp h.disjoint (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1

theorem facet_cost (h : A.Glued S B D c) (hc : A.CommonSlackCenter S c r)
    (ht : A.TwoLevel S) (hr : A.Reached S) (ha : 2 ≤ r) (hf : A.MaxFace F S) (a : ℝ) :
    (A.LiftBound S F a ↔ r-1 ≤ a) ∧ (A.SectionBound S F a ↔ r-1 ≤ a) := by
  obtain ⟨x,hx,y,hy,hn,hd⟩ := h.ridge_pair hf
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  exact hc.ridge_cost ht hr hf ha (Finset.mem_sdiff.mpr ⟨h.sub_left hx,hxf⟩)
    (Finset.mem_sdiff.mpr ⟨h.sub_right hy,hyf⟩) hn hd a

#print axioms ridge_pair
#print axioms facet_cost
end Winter.Cloud.Glued
