import WinterGluedFaces

/-! Facets of a free sum restrict to facets on each summand. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud.Glued
variable {L : Type*} {A : Cloud L} {S B D F G T : Finset L}
  {c : StrongDual ℝ (A.Space S)}

theorem trace_ex (h : A.Glued S B D c) (he : A.Ex F S) (hn : (B ∩ F).Nonempty) :
    A.Ex (B ∩ F) B := by
  obtain ⟨_,_,u,hu,h0,h1⟩ := he
  exact ⟨Finset.inter_subset_left,hn,u,hu,fun _ hi => h0 _ (Finset.mem_inter.mp hi).2,
    fun _ hi he => h1 _ (h.sub_left hi) (fun hj => he (Finset.mem_inter.mpr ⟨hi,hj⟩))⟩

theorem trace_strict (h : A.Glued S B D c) (he : A.Ex F S) (hp : F ⊂ S) : B ∩ F ⊂ B := by
  obtain ⟨G,hG,hsub⟩ := A.over he hp
  obtain ⟨i,hi⟩ := h.omitted_left hG
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  exact ⟨Finset.inter_subset_left,fun hs => hn (hsub (Finset.mem_inter.mp (hs hi)).2)⟩

theorem trace_max (h : A.Glued S B D c) (hf : A.MaxFace F S) {u : Func L} (hu : u ∈ A.V)
    (hp : 0 < c (A.rep S u hu)) (hz : ∀ i ∈ B ∩ F, u i = 0) :
    ∀ i ∈ B, u i = 0 → i ∈ F := by
  let a := c (A.axis S F)
  let b := c (A.rep S u hu)
  have h1 := A.V.smul_mem a hu
  have h2 := A.V.smul_mem b (A.sl hf).1
  have eq : c (A.rep S _ h1) = c (A.rep S _ h2) := by
    change c (a • A.rep S u hu) = c (b • direction hf)
    rw [← axis_eq hf,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact mul_comm a b
  obtain ⟨w,hw,hb,hd⟩ := h.glue _ h1 _ h2 eq
  have hw0 (i) (hi : i ∈ F) : w i = 0 := by
    rcases h.cases (hf.1.1 hi) with hj|hj
    · simp [hb _ hj,hz i (Finset.mem_inter.mpr ⟨hj,hi⟩)]
    simp [hd _ hj,(A.sl hf).2.1 _ hi]
  obtain ⟨k,hk⟩ := A.proportional hf hw hw0
  obtain ⟨y,hy⟩ := h.symm.omitted_left hf
  obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
  have e := hk y (h.sub_right hy)
  rw [hd _ hy,Pi.smul_apply,smul_eq_mul] at e
  have hne : k ≠ 0 := (mul_right_cancel₀ ((A.sl hf).2.2 _ (h.sub_right hy) hn).ne' e).symm ▸ hp.ne'
  intro i hi hi0
  by_contra hn'
  have e' := hk i (h.sub_left hi)
  rw [hb _ hi,Pi.smul_apply,hi0,smul_zero] at e'
  exact (mul_ne_zero hne ((A.sl hf).2.2 _ (h.sub_left hi) hn').ne') e'.symm

theorem trace_nonempty (h : A.Glued S B D c) (hr : A.Reached S) (hf : A.MaxFace F S) :
    (B ∩ F).Nonempty := by
  obtain ⟨x,hx⟩ := h.left
  obtain ⟨y,hy⟩ := h.right
  obtain ⟨u,hu,h0,hp⟩ := A.exposed _ (A.inside hr (h.sub_left hx))
  have pp (i) (hi : i ∈ D) : 0 < u i := hp _ (A.inside hr (h.sub_right hi))
    (fun eq => Finset.disjoint_left.mp h.disjoint hx (eq ▸ hi))
  have hv := h.positive_right u hu (fun i hi => (pp i hi).le) ⟨y,hy,pp _ hy⟩
  by_contra hn
  exact hn ⟨x,Finset.mem_inter.mpr ⟨hx,h.trace_max hf hu hv
    (fun i hi => (hn ⟨i,hi⟩).elim) x hx h0⟩⟩

theorem facet_left_of_nonempty (h : A.Glued S B D c) (hf : A.MaxFace F S)
    (hn : (B ∩ F).Nonempty) : A.MaxFace (B ∩ F) B := by
  refine ⟨h.trace_ex hf.1 hn,h.trace_strict hf.1 hf.2.1,?_⟩
  intro T he hsub hp
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hp.2
  obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hs,_,u,hu,h0,h1⟩ := he
  have hv := h.positive_left u hu
    (fun i hi => if e : i ∈ T then (h0 _ e).ge else (h1 _ hi e).le) ⟨x,hx,h1 _ hx hx'⟩
  intro i hi
  exact Finset.mem_inter.mpr ⟨hs hi,h.trace_max hf hu hv (fun _ hj => h0 _ (hsub hj))
    i (hs hi) (h0 _ hi)⟩

theorem facet_left (h : A.Glued S B D c) (hr : A.Reached S) (hf : A.MaxFace F S) :
    A.MaxFace (B ∩ F) B := h.facet_left_of_nonempty hf (h.trace_nonempty hr hf)

theorem facet_left_of_two (h : A.Glued S B D c) (ht : A.TwoLevel S) (hf : A.MaxFace F S) :
    A.MaxFace (B ∩ F) B := h.facet_left_of_nonempty hf (h.trace_left ht hf)

#print axioms facet_left
#print axioms facet_left_of_two
end Winter.Cloud.Glued
