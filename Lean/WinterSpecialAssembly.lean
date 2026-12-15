import WinterSpecialSum
import WinterGluedCover

/-! Sufficiency of the construction with any finite number of
summands and any special simplex of the indicated size. -/
noncomputable section
open scoped Classical
open AffineExtension Set
namespace Winter
open Cloud
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P S F B : Finset E} {k : ℕ} {c : StrongDual ℝ ((polytope P).Space S)}

theorem Cloud.Glued.block_value (hg : (polytope P).Glued S B (S \ B) c)
    (hh : HannerFace (convexHull ℝ (B : Set E)))
    {T} (hT : (polytope P).SpecialSimplex B T) (he : T.card = k+1)
    (hb : (T.card : ℝ) • hg.leftCenter = ∑ i ∈ T, (polytope P).ev B i)
    (hr : (polytope P).Reached S) (hf : (polytope P).MaxFace F S)
    {u} (hu : u ∈ (polytope P).V) (hz : ∀ i ∈ F, u i = 0)
    {x} (hx : x ∈ B) (hn : x ∉ F) :
    ((k:ℝ)+1) * c ((polytope P).rep S u hu) = u x := by
  let A := polytope P
  have hbs := true_subset (P := P) (hg.sub_left.trans (A.inside hr))
  have ht := ((hannerFace_iff_rows hg.left).mp hh).1
  rw [hbs] at ht
  have ht' : A.TwoLevel B := ht
  have hfb := hg.facet_left hr hf
  obtain ⟨v,hv,h0,h1⟩ := ht' hfb
  have vx := h1 x hx (fun e => hn (Finset.mem_inter.mp e).2)
  obtain ⟨a,ha⟩ := proportional_to hfb hv h0 ⟨x,hx,by simp [vx]⟩ hu
    (fun _ hi => hz _ (Finset.mem_inter.mp hi).2)
  have hsum := congrArg (fun f : StrongDual ℝ (A.Space B) => f (A.rep B v hv)) hb
  change (T.card : ℝ) * hg.leftCenter (A.rep B v hv) =
    (∑ i ∈ T, A.ev B i) (A.rep B v hv) at hsum
  have eq : A.rep B v hv = ht'.row (B ∩ F) := by
    apply Subtype.ext
    funext i
    change v i = _
    have ew := ht'.row_eq hfb i.property
    rw [ev_apply,at_mem i.property] at ew
    rw [ew]
    split
    · exact h0 i (by assumption)
    exact h1 i i.property (by assumption)
  rw [eq,ht'.row_sum hfb hT.subset,hT.meets hfb,Nat.cast_one,← eq,he,Nat.cast_add,
    Nat.cast_one,hg.leftCenter_rep] at hsum
  have e := hg.center_eq_left hu (A.V.smul_mem a hv) ha
  change c (A.rep S u hu) = c (a • A.rep S v hv) at e
  rw [e,map_smul,smul_eq_mul,mul_left_comm,hsum,ha x hx,vx]

theorem SpecialSum.proper (h : SpecialSum P S k) :
    ∀ G, (polytope P).Ex G S → G ⊂ S → HannerFace (convexHull ℝ (G : Set E)) := by
  obtain ⟨_,c,parts,cover,hp⟩ := h
  apply hanner_proper_of_glued_cover
  intro i hi
  obtain ⟨B,⟨hb,hib⟩,_⟩ := cover i hi
  obtain ⟨hg,hh,_⟩ := hp B hb
  exact ⟨B,c,hib,hg,hh⟩

theorem SpecialSum.assemble (h : SpecialSum P S k) (hr : (polytope P).Reached S) :
    (polytope P).TwoLevel S ∧
      ∃ B c, (polytope P).Glued S B (S \ B) c ∧
        (polytope P).CommonSlackCenter S c ((k:ℝ)+1) := by
  let A := polytope P
  obtain ⟨⟨j,hj⟩,c,parts,cover,hp⟩ := h
  obtain ⟨B,⟨hb,_⟩,_⟩ := cover j hj
  obtain ⟨hg,_⟩ := hp B hb
  have eq {F} (hf : A.MaxFace F S) {u} (hu : u ∈ A.V) (h0 : ∀ i ∈ F, u i = 0)
      (x) (hx : x ∈ S) (hn : x ∉ F) : ((k:ℝ)+1) * c (A.rep S u hu) = u x := by
    obtain ⟨D,⟨hd,hxd⟩,_⟩ := cover x hx
    obtain ⟨hD,hh,_,hT,e,he⟩ := hp D hd
    exact hD.block_value hh hT e he hr hf hu h0 hxd hn
  have ht : A.TwoLevel S := by
    intro F hf
    obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hf.2.1.2
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
    have he := eq hf (A.sl hf).1 (A.sl hf).2.1
    let a := A.slack F S x
    refine ⟨a⁻¹ • A.slack F S,A.V.smul_mem _ (A.sl hf).1,
      fun i hi => by simp [(A.sl hf).2.1 i hi],fun i hi hni => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,← he i hi hni,he x hx hn]
    exact inv_mul_cancel₀ ((A.sl hf).2.2 x hx hn).ne'
  refine ⟨ht,B,c,hg,(ht.center_iff_rows hr hg.size).mpr ⟨hg.one,?_⟩⟩
  intro F hf
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hf.2.1.2
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  rw [TwoLevel.row,dif_pos hf]
  exact (eq hf (ht hf).choose_spec.1 (ht hf).choose_spec.2.1 x hx hn).trans
    ((ht hf).choose_spec.2.2 x hx hn)

#print axioms Cloud.Glued.block_value
#print axioms SpecialSum.proper
#print axioms SpecialSum.assemble
end Winter
