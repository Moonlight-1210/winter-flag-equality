import WinterGluedFacets

/-! Converse face and normalized slack formulas for a free sum. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud.Glued
variable {L : Type*} {A : Cloud L} {S B D F G T : Finset L} {r : ℝ}
  {c : StrongDual ℝ (A.Space S)}

theorem ex_of_traces (h : A.Glued S B D c) (hs : F ⊆ S)
    (hb : A.Ex (B ∩ F) B) (hp : B ∩ F ⊂ B)
    (hd : A.Ex (D ∩ F) D) (hq : D ∩ F ⊂ D) : A.Ex F S := by
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hp.2
  obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨y,hy⟩ := Finset.sdiff_nonempty.mpr hq.2
  obtain ⟨hy,hy'⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨_,hn,u,hu,u0,u1⟩ := hb
  obtain ⟨_,_,v,hv,v0,v1⟩ := hd
  let a := c (A.rep S u hu)
  let b := c (A.rep S v hv)
  have ha : 0 < a := h.positive_left u hu
    (fun i hi => if e : i ∈ B ∩ F then (u0 _ e).ge else (u1 _ hi e).le) ⟨x,hx,u1 _ hx hx'⟩
  have hb : 0 < b := h.positive_right v hv
    (fun i hi => if e : i ∈ D ∩ F then (v0 _ e).ge else (v1 _ hi e).le) ⟨y,hy,v1 _ hy hy'⟩
  have h1 := A.V.smul_mem b hu
  have h2 := A.V.smul_mem a hv
  have eq : c (A.rep S _ h1) = c (A.rep S _ h2) := by
    change c (b • A.rep S u hu) = c (a • A.rep S v hv)
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact mul_comm b a
  obtain ⟨w,hw,eb,ed⟩ := h.glue _ h1 _ h2 eq
  refine ⟨hs,hn.mono Finset.inter_subset_right,w,hw,?_,?_⟩
  · intro i hi
    rcases h.cases (hs hi) with hj|hj
    · simp [eb _ hj,u0 _ (Finset.mem_inter.mpr ⟨hj,hi⟩)]
    simp [ed _ hj,v0 _ (Finset.mem_inter.mpr ⟨hj,hi⟩)]
  intro i hi hn
  rcases h.cases hi with hj|hj
  · rw [eb _ hj,Pi.smul_apply,smul_eq_mul]
    exact mul_pos hb (u1 _ hj (fun e => hn (Finset.mem_inter.mp e).2))
  rw [ed _ hj,Pi.smul_apply,smul_eq_mul]
  exact mul_pos ha (v1 _ hj (fun e => hn (Finset.mem_inter.mp e).2))

theorem facet_iff (h : A.Glued S B D c) (hr : A.Reached S) :
    A.MaxFace F S ↔ F ⊆ S ∧ A.MaxFace (B ∩ F) B ∧ A.MaxFace (D ∩ F) D := by
  refine ⟨fun hf => ⟨hf.1.1,h.facet_left hr hf,h.symm.facet_left hr hf⟩,?_⟩
  rintro ⟨hs,hb,hd⟩
  have he := h.ex_of_traces hs hb.1 hb.2.1 hd.1 hd.2.1
  have hp : F ⊂ S := ⟨hs,fun e => hb.2.1.2 (Finset.subset_inter (Finset.Subset.refl _)
    (h.sub_left.trans e))⟩
  refine ⟨he,hp,?_⟩
  intro G hg hsub hpg
  have hi : B ∩ F ⊆ B ∩ G := Finset.inter_subset_inter (Finset.Subset.refl _) hsub
  have hj : D ∩ F ⊆ D ∩ G := Finset.inter_subset_inter (Finset.Subset.refl _) hsub
  have hbb := hb.2.2 _ (h.trace_ex hg (hb.1.2.1.mono hi)) hi (h.trace_strict hg hpg)
  have hdd := hd.2.2 _ (h.symm.trace_ex hg (hd.1.2.1.mono hj)) hj (h.symm.trace_strict hg hpg)
  intro i hi'
  rcases h.cases (hg.1 hi') with hi''|hi''
  · exact (Finset.mem_inter.mp (hbb (Finset.mem_inter.mpr ⟨hi'',hi'⟩))).2
  exact (Finset.mem_inter.mp (hdd (Finset.mem_inter.mpr ⟨hi'',hi'⟩))).2

theorem assemble (h : A.Glued S B D c) (hr : A.Reached S)
    (tb : A.TwoLevel B) (td : A.TwoLevel D)
    (cb : A.CommonSlackCenter B h.leftCenter r)
    (cd : A.CommonSlackCenter D h.symm.leftCenter r) :
    A.TwoLevel S ∧ A.CommonSlackCenter S c r := by
  constructor
  · intro F hf
    have hb := h.facet_left hr hf
    have hd := h.symm.facet_left hr hf
    obtain ⟨u,hu,u0,u1⟩ := tb hb
    obtain ⟨v,hv,v0,v1⟩ := td hd
    have eb := cb.normalized hb u hu u0 u1
    have ed := cd.normalized hd v hv v0 v1
    rw [h.leftCenter_rep] at eb
    rw [h.symm.leftCenter_rep] at ed
    have eq := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one eb) (eb.trans ed.symm)
    obtain ⟨w,hw,h1,h2⟩ := h.glue _ hu _ hv eq
    refine ⟨w,hw,?_,?_⟩
    · intro i hi
      rcases h.cases (hf.1.1 hi) with hj|hj
      · exact (h1 _ hj).trans (u0 _ (Finset.mem_inter.mpr ⟨hj,hi⟩))
      exact (h2 _ hj).trans (v0 _ (Finset.mem_inter.mpr ⟨hj,hi⟩))
    intro i hi hn
    rcases h.cases hi with hj|hj
    · exact (h1 _ hj).trans (u1 _ hj (fun e => hn (Finset.mem_inter.mp e).2))
    exact (h2 _ hj).trans (v1 _ hj (fun e => hn (Finset.mem_inter.mp e).2))
  refine ⟨h.one,?_,?_⟩
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := has_rep v
    rw [← h.leftCenter_rep hu]
    apply cb.positive
    intro i hi
    rw [at_rep hi]
    simpa [at_rep (h.sub_left hi)] using hv _ (h.sub_left hi)
  intro F hf u hu h0 h1
  rw [← h.leftCenter_rep hu]
  exact cb.normalized (h.facet_left hr hf) u hu (fun i hi => h0 _ (Finset.mem_inter.mp hi).2)
    (fun i hi hn => h1 _ (h.sub_left hi) (fun hj => hn (Finset.mem_inter.mpr ⟨hi,hj⟩)))

#print axioms facet_iff
#print axioms assemble
end Winter.Cloud.Glued
