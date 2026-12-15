import WinterSlackCenter
import WinterRidgeLoss

/-! For a first obstruction with a common normalized slack value, each
witness pair realizes the same distance, determined by that value alone. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F : Finset L} {x y : L} {r : ℝ}
  {c : StrongDual ℝ (A.Space S)}

theorem FirstLoss.center_norm (h : A.FirstLoss S F) (ht : A.TwoLevel A.P)
    (hc : A.CommonSlackCenter S c r) (hx : x ∈ S \ F) (hy : y ∈ S \ F)
    {u : Func L} (hu : u ∈ A.V) (hb : ∀ i ∈ F, u i = 0 ∨ u i = 1)
    (hd : 1 < u x - u y) :
    ‖A.probe F x - A.probe F y‖ = 2*(r-1) := by
  have hf := h.pair.1
  have hs := ht.face h.face
  have hr : A.Reached F := .step (reached_of_ex .root h.face) hf
  have hn : 1 < F.card := by
    by_contra! hn
    obtain ⟨i,hi⟩ := hf.1.2.1
    have e (j) (hj : j ∈ F) : u j = (u i • (1 : Func L)) j := by
      rw [Finset.card_le_one.mp hn j hj i hi,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
    have he := hs.equal_diff hf (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
      (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2 hu (A.V.smul_mem _ A.unit) e
    simp at he
    linarith
  have disj (T) (hT : A.MaxFace T F) :
      A.offState F c r y (A.axis F T) = 0 ∨ A.offState F c r x (A.axis F T) = 0 := by
    obtain ⟨G,hG,he⟩ := hf.1.lift_facet hT
    by_contra! hh
    exact h.ridge ht hx hy hu hb hd hT hG he
      ((hc.off_row hs hf hT hG he hx).2.mp hh.2)
      ((hc.off_row hs hf hT hG he hy).2.mp hh.1)
  rw [← hc.off_diff hs hf hx hy,
    disjoint_norm hr hn _ _ (hc.off_nonneg hs hf hy) (hc.off_nonneg hs hf hx) disj,
    hc.off_mass hs hf hy,hc.off_mass hs hf hx]
  ring

/-- The numerical lower bound on the center parameter is a conclusion,
even for an abstract cloud. -/
theorem FirstLoss.center_cost (h : A.FirstLoss S F) (ht : A.TwoLevel A.P)
    (hc : A.CommonSlackCenter S c r) :
    3 ≤ r ∧ ∀ a : ℝ, (A.LiftBound S F a ↔ r-1 ≤ a) ∧
      (A.SectionBound S F a ↔ r-1 ≤ a) := by
  obtain ⟨hf,x,hx,y,hy,p,q,hp,hq,he⟩ := h.pair
  have hs : F ⊆ A.P := hf.1.1.trans h.face.1
  have hu := A.V.add_mem hp.1.1 hq.1.1
  have hb (i) (hi : i ∈ F) : (p+q) i = 0 ∨ (p+q) i = 1 := by
    simp only [Pi.add_apply]
    rcases hp.1.binary i (hs hi) with e|e <;> rcases hq.1.binary i (hs hi) with f|f <;>
      (first | left; linarith [he i hi] | right; linarith [he i hi])
  have hd : (p+q) x - (p+q) y = 2 := by norm_num [hp.2,hq.2]
  have hd' : 1 < (p+q) x - (p+q) y := by linarith
  have hn := h.center_norm ht hc hx hy hu hb hd'
  have hh := h.pair_cost ht hx hy hu hb hd'
  have hv := A.V.sub_mem (A.V.smul_mem (2:ℝ) hu) A.unit
  have hl : A.LiftBound S F (max 1 (r-1)) :=
    (hh _).1.mpr ⟨le_max_left _ _,hn.trans_le (mul_le_mul_of_nonneg_left
      (le_max_right _ _) (by norm_num))⟩
  obtain ⟨v,hv',ev,hv1⟩ := hl _ hv (by
    intro i hi
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply]
    rcases hb i hi with e|e <;> rw [e] <;> norm_num)
  have e := (ht.face h.face).equal_diff hf (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
    (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2 hv' hv ev
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply] at e
  have hl' : 2 ≤ max 1 (r-1) := by
    linarith [(abs_le.mp (hv1 x (Finset.mem_sdiff.mp hx).1)).2,
      (abs_le.mp (hv1 y (Finset.mem_sdiff.mp hy).1)).1]
  have hr := (le_max_iff.mp hl').resolve_left (by norm_num)
  refine ⟨by linarith,fun a => ?_⟩
  have eq : 1 ≤ a ∧ ‖A.probe F x - A.probe F y‖ ≤ 2*a ↔ r - 1 ≤ a := by
    rw [hn]
    constructor
    · intro h'
      linarith [h'.2]
    intro h'
    constructor <;> linarith
  exact ⟨(hh a).1.trans eq,(hh a).2.trans eq⟩

#print axioms FirstLoss.center_norm
#print axioms FirstLoss.center_cost
end Winter.Cloud
