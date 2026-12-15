import WinterTopCut
import WinterObstructionCost

/-! At cost above two the opposite layer is a join, partitioned
canonically by the dual distances of evaluations. -/
noncomputable section
open scoped Classical
open AffineExtension Set
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F : Finset L} {x y z : L}

theorem TwoLevel.small_pair (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F)
    (hc : ∀ u ∈ A.V, Effect F u →
      u ∈ convexHull ℝ {v | v ∈ A.V ∧ ∀ z ∈ F, v z = 0 ∨ v z = 1})
    (hh : ∀ u ∈ A.V, (∀ z ∈ F, u z = 0 ∨ u z = 1) → u x - u y ≤ 1) :
    ‖A.probe F x - A.probe F y‖ ≤ 2 := by
  have ha (u) (hu : u ∈ A.V) (he : Effect F u) : u x - u y ≤ 1 := by
    let l := atLabel x - atLabel y
    change u ∈ {v | l v ≤ 1}
    apply convexHull_min _ (convex_halfSpace_le l.isLinear 1) (hc u hu he)
    rintro v ⟨hv,hb⟩
    exact hh v hv hb
  -- Control the norm using the values on binary effects.
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
    intro v hn
    obtain ⟨u,hu,rfl⟩ := has_rep v
    have hw (i) (hi : i ∈ F) : |u i| ≤ 1 := by
      rw [← Real.norm_eq_abs,← hn]
      exact norm_le_pi_norm (A.rep F u hu).val ⟨i,hi⟩
    have hp := ha _ (A.V.smul_mem (1/2:ℝ) (A.V.add_mem A.unit hu)) (by
      intro i hi
      simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.one_apply]
      constructor <;> linarith [abs_le.mp (hw i hi)])
    have hm := ha _ (A.V.smul_mem (1/2:ℝ) (A.V.sub_mem A.unit hu)) (by
      intro i hi
      simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.one_apply]
      constructor <;> linarith [abs_le.mp (hw i hi)])
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,Pi.one_apply] at hp hm
    rw [ht.delta hf hx hy hu,Real.norm_eq_abs,abs_le]
    change -(2:ℝ) ≤ _ ∧ _ ≤ 2
    constructor <;> linarith

def Cluster (A : Cloud L) (S F : Finset L) (x : L) :=
  (S \ F).filter fun y => ‖A.probe F x - A.probe F y‖ ≤ 2

variable (hc : ∀ u ∈ A.V, Effect F u →
      u ∈ convexHull ℝ {v | v ∈ A.V ∧ ∀ z ∈ F, v z = 0 ∨ v z = 1})

include hc in
theorem FirstLoss.far (h : A.FirstLoss S F) (ht : A.TwoLevel A.P)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F) (hd : 2 < ‖A.probe F x - A.probe F y‖) :
    ∃ u ∈ A.V, (∀ j ∈ F, u j = 0 ∨ u j = 1) ∧ 1 < u x - u y := by
  by_contra! hn
  exact hd.not_ge ((ht.face h.face).small_pair h.pair.1 hx hy hc hn)

include hc in
theorem FirstLoss.transitive (h : A.FirstLoss S F) (ht : A.TwoLevel A.P)
    (hl : ¬ A.LiftBound S F 2)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F)
    (ha : ‖A.probe F x - A.probe F z‖ ≤ 2) (hb : ‖A.probe F z - A.probe F y‖ ≤ 2) :
    ‖A.probe F x - A.probe F y‖ ≤ 2 := by
  by_contra! hd
  obtain ⟨u,hu,hb',hd'⟩ := h.far hc ht hx hy hd
  apply hl
  apply (h.pair_cost ht hx hy hu hb' hd' 2).1.mpr
  refine ⟨by norm_num,?_⟩
  have := norm_sub_le_norm_sub_add_norm_sub (A.probe F x) (A.probe F z) (A.probe F y)
  linarith

include hc in
theorem FirstLoss.cluster_respects (h : A.FirstLoss S F) (ht : A.TwoLevel A.P)
    (hl : ¬ A.LiftBound S F 2) (hx : x ∈ S \ F) :
    A.RespectsRidges S F (A.Cluster S F x) := by
  intro r hr hr' z hz y hy hz0 hy0 hxc
  apply Finset.mem_filter.mpr
  refine ⟨hy,h.transitive hc ht hl hx hy (Finset.mem_filter.mp hxc).2 ?_⟩
  by_contra! hd
  obtain ⟨u,hu,hb,hd'⟩ := h.far hc ht hz hy hd
  obtain ⟨_,T,hT,h0,h1⟩ := hr'
  obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr hT.2.1.2
  obtain ⟨hi,hni⟩ := Finset.mem_sdiff.mp hi
  exact h.ridge_slack ht hz hy hu hb hd' hT hr.1 (fun z hz => (hr.effect z hz).1)
    h0 hi (by rw [h1 _ hi hni];norm_num) hz0 hy0

include hc in
theorem FirstLoss.top_join (h : A.FirstLoss S F) (ht : A.TwoLevel A.P)
    (hl : ¬ A.LiftBound S F 2) (hx : x ∈ S \ F) :
    A.Detaches (A.Cluster S F x) (S \ F) := by
  obtain ⟨hf,a,ha,b,hb,p,q,hp,hq,he⟩ := h.pair
  have hs : F ⊆ A.P := hf.1.1.trans h.face.1
  have hu := A.V.add_mem hp.1.1 hq.1.1
  have hbin (i) (hi : i ∈ F) : (p+q) i = 0 ∨ (p+q) i = 1 := by
    simp only [Pi.add_apply]
    rcases hp.1.binary i (hs hi) with e|e <;> rcases hq.1.binary i (hs hi) with f|f <;>
      (first | left; linarith [he i hi] | right; linarith [he i hi])
  have hd : 1 < (p+q) a - (p+q) b := by norm_num [hp.2,hq.2]
  have hn : (p+q) a ≠ (p+q) b := by linarith
  have cut := (h.cluster_respects hc ht hl hx).cut (ht.face h.face) hf ha hb hu hn
  have hr : ‖A.probe F x - A.probe F x‖ ≤ 2 := by
    have e : A.probe F x - A.probe F x = 0 := sub_self (A.probe F x)
    rw [e]
    exact ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) (fun f _ => by simp)
  refine ⟨⟨x,Finset.mem_filter.mpr ⟨hx,hr⟩⟩,⟨Finset.filter_subset _ _,?_⟩,cut⟩
  intro he
  have ha' := (Finset.mem_filter.mp (he ha)).2
  have hb' := (Finset.mem_filter.mp (he hb)).2
  have ha'' : ‖A.probe F a - A.probe F x‖ ≤ 2 := (norm_sub_rev (A.probe F a) (A.probe F x)).le.trans ha'
  have hh := h.transitive hc ht hl ha hb ha'' hb'
  exact hl ((h.pair_cost ht ha hb hu hbin hd 2).1.mpr ⟨by norm_num,by linarith⟩)

#print axioms TwoLevel.small_pair
#print axioms FirstLoss.transitive
#print axioms FirstLoss.top_join
end Winter.Cloud
