import WinterGluedCenter

/-! Faces and common slack centers on the summands of a free sum. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud.Glued
variable {L : Type*} {A : Cloud L} {S B D F G T : Finset L} {r : ℝ}
  {c : StrongDual ℝ (A.Space S)}

theorem proper_left (h : A.Glued S B D c) (he : A.Ex T B) (hp : T ⊂ B) : A.Ex T S := by
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hp.2
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hs,ht,u,hu,h0,h1⟩ := he
  let b := c (A.rep S u hu)
  have hb : 0 < b := h.positive_left u hu
    (fun i hi => if e : i ∈ T then (h0 _ e).ge else (h1 _ hi e).le) ⟨x,hx,h1 _ hx hn⟩
  have hk := A.V.smul_mem b A.unit
  have eq : c (A.rep S u hu) = c (A.rep S _ hk) := by
    change b = c (b • A.unitVec S)
    rw [map_smul,smul_eq_mul,h.one,mul_one]
  obtain ⟨w,hw,e1,e2⟩ := h.glue _ hu _ hk eq
  refine ⟨hs.trans h.sub_left,ht,w,hw,fun i hi => (e1 _ (hs hi)).trans (h0 _ hi),?_⟩
  intro i hi hni
  rcases h.cases hi with hj|hj
  · exact (e1 i hj).symm ▸ h1 _ hj hni
  simpa [e2 _ hj] using hb

private theorem inter_ex (h : A.Glued S B D c) (he : A.Ex F S) (hn : (B ∩ F).Nonempty) :
    A.Ex (B ∩ F) B := by
  obtain ⟨_,_,u,hu,h0,h1⟩ := he
  exact ⟨Finset.inter_subset_left,hn,u,hu,fun i hi => h0 _ (Finset.mem_inter.mp hi).2,
    fun i hi he => h1 _ (h.sub_left hi) (fun hj => he (Finset.mem_inter.mpr ⟨hi,hj⟩))⟩

theorem lift_left (h : A.Glued S B D c) (hf : A.MaxFace T B) :
    ∃ G, A.MaxFace G S ∧ ∀ i ∈ B, i ∈ G ↔ i ∈ T := by
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hf.2.1.2
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨G,hG,hs,hxG⟩ := (h.proper_left hf.1 hf.2.1).over_avoiding (h.sub_left hx) hn
  have hsub : T ⊆ B ∩ G := Finset.subset_inter hf.1.1 hs
  have he := h.inter_ex hG.1 (hf.1.2.1.mono hsub)
  have he' := hf.2.2 _ he hsub ⟨he.1,fun e => hxG (Finset.mem_inter.mp (e hx)).2⟩
  exact ⟨G,hG,fun i hi => ⟨fun hg => he' (Finset.mem_inter.mpr ⟨hi,hg⟩),fun hj => hs hj⟩⟩

theorem two_left (h : A.Glued S B D c) (ht : A.TwoLevel S) : A.TwoLevel B := by
  intro T hf
  obtain ⟨G,hG,he⟩ := h.lift_left hf
  obtain ⟨u,hu,h0,h1⟩ := ht hG
  exact ⟨u,hu,fun i hi => h0 _ ((he i (hf.1.1 hi)).mpr hi),
    fun i hi hn => h1 _ (h.sub_left hi) (mt (he i hi).mp hn)⟩

def leftCenter (_h : A.Glued S B D c) : StrongDual ℝ (A.Space B) :=
  (c.toLinearMap.comp ((A.restriction S).rangeRestrict.comp (A.prolong B))).toContinuousLinearMap

theorem leftCenter_rep (h : A.Glued S B D c) {u : Func L} (hu : u ∈ A.V) :
    h.leftCenter (A.rep B u hu) = c (A.rep S u hu) := by
  apply h.center_eq_left (A.prolong B (A.rep B u hu)).property hu
  intro i hi
  rw [prolong_val _ _ _ _ hi,at_rep hi]

theorem center_left (h : A.Glued S B D c) (ht : A.TwoLevel S) (hc : A.CommonSlackCenter S c r) :
    A.CommonSlackCenter B h.leftCenter r := by
  refine ⟨(h.leftCenter_rep A.unit).trans h.one,?_,?_⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := has_rep v
    have hn (i) (hi : i ∈ B) : 0 ≤ w i := by simpa [at_rep hi] using hv i hi
    rw [h.leftCenter_rep hw]
    by_cases he : ∃ i ∈ B, 0 < w i
    · exact (h.positive_left w hw hn he).le
    push Not at he
    rw [h.center_eq_left hw A.V.zero_mem (fun i hi => le_antisymm (he i hi) (hn i hi))]
    exact (map_zero c).ge
  intro T hf u hu h0 h1
  obtain ⟨G,hG,he⟩ := h.lift_left hf
  obtain ⟨v,hv,v0,v1⟩ := ht hG
  have eq (i) (hi : i ∈ B) : u i = v i := by
    by_cases hi' : i ∈ G
    · rw [h0 _ ((he i hi).mp hi'),v0 _ hi']
    rw [h1 _ hi (mt (he i hi).mpr hi'),v1 _ (h.sub_left hi) hi']
  rw [h.leftCenter_rep,h.center_eq_left hu hv eq]
  exact hc.normalized hG v hv v0 v1

#print axioms proper_left
#print axioms two_left
#print axioms center_left
end Winter.Cloud.Glued
