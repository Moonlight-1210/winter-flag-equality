import WinterStarCompletion
import NumericalAffine

/-! Rounding to the floor of the common block sum preserves every pinned
coordinate. It follows that all extreme effects are binary, and that the
sup norm space of affine functions has numerical index one. -/
noncomputable section
open scoped Classical
open Set AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F : Finset L} {u : Func L}

namespace StarData

private theorem choose_binary (B : Finset L) (hu : Effect B u) :
    ∃ T : Finset L, B.filter (fun i => u i = 1) ⊆ T ∧
      T ⊆ B.filter (fun i => u i ≠ 0) ∧ T.card = ⌊∑ i ∈ B, u i⌋₊ := by
  apply Finset.exists_subsuperset_card_eq
  · intro i hi
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨ha,by rw [hb]; norm_num⟩
  · apply Nat.le_floor
    rw [← Finset.sum_boole]
    apply Finset.sum_le_sum
    intro i hi
    split
    · exact le_of_eq (Eq.symm (by assumption))
    exact (hu _ hi).1
  · rw [← Nat.floor_natCast (R := ℝ) (B.filter _).card]
    apply Nat.floor_mono
    rw [← Finset.sum_boole]
    apply Finset.sum_le_sum
    intro i hi
    split
    · exact (hu _ hi).2
    rename_i h
    exact (not_ne_iff.mp h).le

variable (D : StarData A S F)

theorem round (hv : u ∈ A.V) (hu : Effect S u) :
    ∃ v ∈ A.V, (∀ i ∈ S, v i = 0 ∨ v i = 1) ∧
      (∀ i, Pin S u i → v i = u i) ∧
      ∀ x ∈ S \ F, ∑ i ∈ D.block x, v i = (⌊∑ i ∈ D.block x, u i⌋₊ : ℝ) := by
  have eh (x) : Effect (D.block x) u := fun _ hi => hu _ (Finset.mem_filter.mp hi).1
  choose T ht hs hc using fun x => choose_binary _ (eh x)
  let f : Func L := fun i => if i ∈ T (D.owner i) then 1 else 0
  have val (x) : ∑ i ∈ D.block x, f i = (⌊∑ i ∈ D.block x, u i⌋₊ : ℝ) := by
    have e : (D.block x).filter (fun i => i ∈ T (D.owner i)) = T x := by
      ext i
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hi,hm⟩
        rwa [(Finset.mem_filter.mp hi).2] at hm
      intro hi
      have hb := (Finset.mem_filter.mp (hs x hi)).1
      exact ⟨hb,by rwa [(Finset.mem_filter.mp hb).2]⟩
    unfold f
    rw [Finset.sum_boole,e,hc]
  obtain ⟨v,hv',ev⟩ := D.interpolate (u := f)
    fun x hx y hy => by rw [val,val,D.same_sum hx hy hv]
  refine ⟨v,hv',?_,?_,?_⟩
  · intro i hi
    rw [ev _ hi]
    unfold f
    split <;> simp
  · rintro i ⟨hi,he⟩
    rw [ev _ hi]
    have hm : i ∈ D.block (D.owner i) := Finset.mem_filter.mpr ⟨hi,rfl⟩
    rcases he with h|h
    · have hn : i ∉ T (D.owner i) := fun e => (Finset.mem_filter.mp (hs _ e)).2 h
      simp [f,hn,h]
    have h' := ht _ (Finset.mem_filter.mpr ⟨hm,h⟩)
    simp [f,h',h]
  intro x _
  exact (Finset.sum_congr rfl (fun i hi => ev _ (Finset.mem_filter.mp hi).1)).trans (val x)

include D in
theorem extreme_binary (hv : u ∈ A.V) (hu : Effect S u) (he : A.model.Extreme S u) :
    ∀ i ∈ S, u i = 0 ∨ u i = 1 := by
  obtain ⟨v,hm,hb,hp,_⟩ := D.round hv hu
  have h := A.model.fixed_of_extreme hu hv he _ (A.V.sub_mem hm hv)
    (fun i hi => sub_eq_zero.mpr (hp i hi))
  intro i hi
  rw [← sub_eq_zero.mp (show v i - u i = 0 from h i hi)]
  exact hb i hi

end StarData

open Numerical

/-- A test using only the extreme effects of this configuration.
No extension property on any face is needed. -/
def BinaryExtreme (A : Cloud L) (S : Finset L) : Prop :=
  ∀ u ∈ A.V, Effect S u → A.model.Extreme S u → ∀ i ∈ S, u i = 0 ∨ u i = 1

private theorem center_ball {f : Func L} (hf : f ∈ A.V) (he : Effect S f) :
    A.rep S ((2:ℝ) • f - 1) (A.V.sub_mem (A.V.smul_mem _ hf) A.unit) ∈
      Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,norm_le_iff _ zero_le_one]
  intro i hi
  rw [ev_apply,at_rep hi]
  change |2 * f i - 1| ≤ 1
  exact abs_le.mpr ⟨by linarith [(he _ hi).1],by linarith [(he _ hi).2]⟩

theorem BinaryExtreme.saturates (hb : A.BinaryExtreme S)
    {v : A.Space S} (hv : v ∈ (Metric.closedBall 0 1).extremePoints ℝ) :
    ∀ i ∈ S, |A.ev S i v| = 1 := by
  obtain ⟨u,hu,rfl⟩ := has_rep v
  let f : Func L := (2:ℝ)⁻¹ • (u+1)
  have hf : f ∈ A.V := A.V.smul_mem _ (A.V.add_mem hu A.unit)
  have he : Effect S f := by
    have h := hv.1
    rw [Metric.mem_closedBall,dist_zero_right,norm_le_iff _ zero_le_one] at h
    intro i hi
    have e := h i hi
    rw [ev_apply,at_rep hi,abs_le] at e
    change 0 ≤ (2:ℝ)⁻¹ * (u i + 1) ∧ (2:ℝ)⁻¹ * (u i + 1) ≤ 1
    constructor <;> linarith
  have hx : A.model.Extreme S f := by
    intro g hg k hk eg ek eq
    have hh := hv.2 (center_ball (A := A) hg eg) (center_ball (A := A) hk ek)
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by
        apply Subtype.ext
        funext i
        change (1/2:ℝ)*(2*g i-1) + (1/2:ℝ)*(2*k i-1) = u i
        have e : g i + k i = 2*((2:ℝ)⁻¹ * (u i+1)) := eq i i.property
        linarith⟩
    intro i hi
    have e : 2*g i - 1 = u i := congrArg (fun v : A.Space S => v.val ⟨i,hi⟩) hh
    change g i = (2:ℝ)⁻¹ * (u i + 1)
    linarith
  intro i hi
  rw [ev_apply,at_rep hi]
  have h := hb f hf he hx i hi
  change (2:ℝ)⁻¹ * (u i + 1) = 0 ∨ (2:ℝ)⁻¹ * (u i + 1) = 1 at h
  rcases h with h|h
  · rw [show u i = -1 by linarith,abs_neg,abs_one]
  rw [show u i = 1 by linarith,abs_one]

theorem BinaryExtreme.radius (hb : A.BinaryExtreme S) (T : A.Space S →L[ℝ] A.Space S) :
    Numerical.radius T = ‖T‖ := by
  refine le_antisymm (radius_le _) (ContinuousLinearMap.opNorm_le_of_unit_norm
    (radius_nonneg _) ?_)
  intro v hv
  rw [norm_le_iff _ (radius_nonneg _)]
  intro i hi
  refine closure_bound T (A.evaluation_contraction hi) ?_
  have h := closure_convexHull_extremePoints (isCompact_closedBall (0 : A.Space S) 1)
    (convex_closedBall _ _)
  have hmem : v ∈ Metric.closedBall (0 : A.Space S) 1 := by simpa using hv.le
  rw [← h] at hmem
  have hs : (Metric.closedBall (0 : A.Space S) 1).extremePoints ℝ ⊆
      Numerical.saturated (A.ev S i) :=
    fun _ hx => ⟨by simpa using hx.1,hb.saturates hx _ hi⟩
  exact closure_mono (convexHull_mono hs) hmem

theorem BinaryExtreme.index (hb : A.BinaryExtreme S) (hn : S.Nonempty) :
    Numerical.index (A.Space S) = 1 := by
  obtain ⟨i,hi⟩ := hn
  have hn' : Nontrivial (A.Space S) := nontrivial_of_ne (A.unitVec S) 0 (by
    intro h
    have hh := A.at_unit hi
    rw [h,map_zero] at hh
    exact zero_ne_one hh)
  exact le_antisymm index_le_one (lower_index (fun T hT => by rw [hb.radius,hT]))

theorem SimplexStar.index (h : A.SimplexStar S F) (ht : A.TwoLevel S) :
    Numerical.index (A.Space S) = 1 := by
  obtain ⟨D⟩ := h.data ht
  have hb : A.BinaryExtreme S := fun _ hv hu he => D.extreme_binary hv hu he
  exact hb.index (h.facet.1.2.1.mono h.facet.1.1)

#print axioms StarData.round
#print axioms StarData.extreme_binary
#print axioms BinaryExtreme.index
#print axioms SimplexStar.index
end Winter.Cloud
