import WinterPartition
import WinterTheorem

/-! From a partition of the bottom join alone, a dichotomy on a sharp
polytope. Either a bottom part detaches from the entire polytope or the
top is an oriented copy of a selection of genuine bottom vertices. -/
noncomputable section
open scoped Classical
open Set Module WinterBlocks AffineExtension
namespace Winter.Cloud
variable {L I : Type*} {A : Cloud L} {F S : Finset L}

/-- Independent prescription on the two groups, phrased as closure of
the ambient affine value space under a single coordinate projection. -/
def Detaches (A : Cloud L) (B S : Finset L) : Prop :=
  B.Nonempty ∧ B ⊂ S ∧ ∀ u ∈ A.V, ∃ v ∈ A.V, ∀ z ∈ S, v z = if z ∈ B then u z else 0

theorem Detaches.faces {B : Finset L} (h : A.Detaches B S) :
    A.Ex B S ∧ A.Ex (S \ B) S := by
  obtain ⟨v,hv,he⟩ := h.2.2 _ A.unit
  constructor
  · refine ⟨h.2.1.1,h.1,1-v,A.V.sub_mem A.unit hv,?_,?_⟩
    · intro z hz
      simp [he z (h.2.1.1 hz),hz]
    intro z hz hn
    simp [he z hz,hn]
  refine ⟨Finset.sdiff_subset,Finset.sdiff_nonempty.mpr h.2.1.2,v,hv,?_,?_⟩
  · intro z hz
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hz
    simp [he z hs,hn]
  intro z hz hn
  have hb : z ∈ B := by_contra fun h' => hn (Finset.mem_sdiff.mpr ⟨hz,h'⟩)
  simp [he z hz,hb]

theorem height_one (hc : A.model.Cover) (hr : A.Reached S) (h : A.MaxFace F S) :
    ∃ t ∈ A.V, (∀ z ∈ F, t z = 0) ∧ (∀ x : Top F S, t x = 1) := by
  obtain ⟨m,hm,ht⟩ := two_levels hc hr h
  refine ⟨m⁻¹ • A.slack F S,A.V.smul_mem _ (A.sl h).1,?_,?_⟩
  · intro z hz
    simp [(A.sl h).2.1 _ hz]
  intro x
  exact (congrArg (m⁻¹ * ·) (ht _ x.2.1 x.2.2)).trans (inv_mul_cancel₀ hm.ne')

namespace Partition

variable (P : A.Partition F I) [Fintype I] (hc : A.model.Cover)
    (hr : A.Reached S) (h : A.MaxFace F S) {a b : I} (hne : a ≠ b)
include hc hr h hne

theorem dichotomy :
    (∃ i, A.Detaches (F.filter (fun z => P.part z = i)) S) ∨ P.Oriented S := by
  let M := (P.blocks hc hr h hne).data hc hr h
  by_cases hv : M.Vary
  · exact Or.inr (P.orientation hc hr h hne hv)
  unfold Data.Vary at hv
  push Not at hv
  obtain ⟨i,hi⟩ := hv
  have eq (x y : Top F S) : P.coord x i = P.coord y i := by
    apply (bit_presentation hc (.step hr h) (card_gt hne P)).separates
    intro j
    exact congrFun (hi x y) j
  obtain ⟨z,hz,hzi⟩ := P.onto i
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr h.2.1.2
  let x₀ : Top F S := ⟨x,Finset.mem_sdiff.mp hx⟩
  obtain ⟨t,ht,h0,h1⟩ := height_one hc hr h
  refine Or.inl ⟨i,⟨z,Finset.mem_filter.mpr ⟨hz,hzi⟩⟩,
    ⟨(Finset.filter_subset _ _).trans h.1.1,
      fun H => h.2.1.2 (H.trans (Finset.filter_subset _ _))⟩,?_⟩
  intro u hu
  let v := A.prolong F (P.pick i (A.rep F u hu))
  refine ⟨v.val - v.val x₀ • t,A.V.sub_mem v.property (A.V.smul_mem _ ht),?_⟩
  intro w hw
  by_cases hf : w ∈ F
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h0 w hf,mul_zero,sub_zero]
    rw [show v.val w = A.valAt F w (P.pick i (A.rep F u hu)) from A.prolong_val F _ _ hf,
      P.at_pick _ _ hf,at_rep hf]
    simp [hf]
  let y : Top F S := ⟨w,hw,hf⟩
  have he : v.val w = v.val x₀ :=
    DFunLike.congr_fun (eq y x₀) (A.rep F u hu)
  simp [he,show t w = 1 from h1 y,hf]

#print axioms dichotomy
end Partition
end Winter.Cloud

namespace Winter
open Cloud
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S F : Finset E}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem layer_translate (P : (polytope S).Partition F I)
    (h : (polytope S).MaxFace F (vertices S)) (ho : P.Oriented (vertices S)) :
    ∃ (s : ℝ) (v : E) (p : Top F (vertices S) → E), (s = 1 ∨ s = -1) ∧
      (∀ x, p x ∈ F) ∧ Function.Surjective (fun x => P.part (p x)) ∧
      (∀ x, x.val = v + s • p x) ∧ Function.Injective p := by
  obtain ⟨s,p,hs,hp,ho,he⟩ := ho
  obtain ⟨y,hy⟩ := Finset.sdiff_nonempty.mpr h.2.1.2
  let z : Top F (vertices S) := ⟨y,Finset.mem_sdiff.mp hy⟩
  let v := z.val - s • p z
  have hd (x : Top F (vertices S)) : x.val = v + s • p x := by
    let w := x.val - (v + s • p x)
    let l := (innerₗ E).flip w
    have hl : (fun t => l t) ∈ (polytope S).V := ⟨l,0,by simp⟩
    have h0 := he _ hl x z
    have hw : l w = 0 := by
      change l (x.val - (z.val - s • p z + s • p x)) = 0
      rw [map_sub,map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      linarith
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hw)
  refine ⟨s,v,p,hs,hp,ho,hd,?_⟩
  intro x y hxy
  exact Subtype.ext ((hd x).trans (by rw [hxy,← hd y]))

/-- Geometric conclusion for an equality polytope. Only a join partition
of the bottom facet is required. No block presentations, upper-layer
variation or lifting axioms are hypotheses. -/
theorem flag_join_step (hs : affineSpan ℝ (S : Set E) = ⊤)
    (he : W (convexHull ℝ (S : Set E)) = flagCount (convexHull ℝ (S : Set E)))
    (h : (polytope S).MaxFace F (vertices S)) [Fintype I]
    (P : (polytope S).Partition F I) {a b : I} (hne : a ≠ b) :
    (∃ i, (polytope S).Detaches (F.filter (fun z => P.part z = i)) (vertices S)) ∨
    ∃ (s : ℝ) (v : E) (p : Top F (vertices S) → E), (s = 1 ∨ s = -1) ∧
      (∀ x, p x ∈ F) ∧ Function.Surjective (fun x => P.part (p x)) ∧
      (∀ x, x.val = v + s • p x) ∧ Function.Injective p := by
  have hc : (polytope S).model.Cover := (cover_iff_extendsEffects S).mpr ((flag_equality_iff hs).mp he)
  exact (P.dichotomy hc .root h hne).imp_right (layer_translate P h)

#print axioms flag_join_step
end Winter
