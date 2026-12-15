import NumericalBall
import WinterEquality

/-!
For the space of real affine restrictions with the actual sup norm,
affine effect extension implies numerical index one. The closed unit
ball, its extreme points, all norming pairs and all bounded operators
in the numerical index are the Mathlib normed-space objects.
-/
noncomputable section
open Set AffineExtension
open scoped Classical
namespace Winter
open Numerical
namespace Cloud
variable {L : Type*} {A : Cloud L} {S : Finset L}

theorem norm_le_iff (v : A.Space S) {r : ℝ} (hr : 0 ≤ r) :
    ‖v‖ ≤ r ↔ ∀ z ∈ S, |A.ev S z v| ≤ r := by
  change ‖v.val‖ ≤ r ↔ _
  rw [pi_norm_le_iff_of_nonneg hr]
  constructor
  · intro h z hz
    rw [ev_apply,at_mem hz,← Real.norm_eq_abs]
    exact h ⟨z,hz⟩
  intro h z
  have hh := h z z.property
  rw [ev_apply,at_mem z.property,← Real.norm_eq_abs] at hh
  exact hh

theorem evaluation_contraction (A : Cloud L) {z : L} (hz : z ∈ S) : ‖A.ev S z‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
  intro x hx
  rw [Real.norm_eq_abs]
  exact (norm_le_iff x zero_le_one).mp hx.le z hz

private def centered (u : Func L) := (2:ℝ) • u - 1

private theorem cen_mem {u : Func L} (hu : u ∈ A.V) : centered u ∈ A.V :=
  A.V.sub_mem (A.V.smul_mem _ hu) A.unit

private theorem cen_ball {u : Func L} (hu : u ∈ A.V) (he : Effect S u) :
    A.rep S (centered u) (cen_mem hu) ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,norm_le_iff _ zero_le_one]
  intro z hz
  rw [ev_apply,at_rep hz]
  change |2 * u z - 1| ≤ 1
  exact abs_le.mpr ⟨by linarith [(he z hz).1],by linarith [(he z hz).2]⟩

/-- Every extreme point of the actual closed unit ball takes values ±1
at each generator in the sharp configuration. -/
theorem extreme_modulus (hc : A.model.Cover) (hr : A.Reached S)
    {v : A.Space S} (hx : v ∈ (Metric.closedBall 0 1).extremePoints ℝ) :
    ∀ z ∈ S, |A.ev S z v| = 1 := by
  obtain ⟨u,hu,rfl⟩ := has_rep v
  let f : Func L := (1/2:ℝ) • (u+1)
  have hf : f ∈ A.V := A.V.smul_mem _ (A.V.add_mem hu A.unit)
  have he : Effect S f := by
    have h := hx.1
    rw [Metric.mem_closedBall,dist_zero_right,norm_le_iff _ zero_le_one] at h
    intro i hi
    have hh := h i hi
    rw [ev_apply,at_rep hi,abs_le] at hh
    simp only [f,Pi.smul_apply,Pi.add_apply,Pi.one_apply,smul_eq_mul]
    constructor <;> linarith
  have hf' : A.model.Extreme S f := by
    intro g hg k hk eg ek heq
    have hh := hx.2 (cen_ball (A := A) hg eg) (cen_ball (A := A) hk ek)
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by
        apply Subtype.ext
        funext i
        change (1/2:ℝ)*(2*g i-1) + (1/2:ℝ)*(2*k i-1) = u i
        have h : g i + k i = 2*((1/2:ℝ)*(u i + 1)) := heq i i.property
        linarith⟩
    intro i hi
    have h : 2*g i-1 = u i :=
      congrArg (fun z : A.Space S => z.val ⟨i,hi⟩) hh
    change g i = (1/2:ℝ)*(u i+1)
    linarith
  intro z hz
  rw [ev_apply,at_rep hz]
  have hb := A.model.binary_of_cover hc hr f hf he hf' z hz
  change (1/2:ℝ)*(u z + 1) = 0 ∨ (1/2:ℝ)*(u z + 1) = 1 at hb
  rcases hb with h|h
  · rw [show u z = -1 by linarith,abs_neg,abs_one]
  rw [show u z = 1 by linarith,abs_one]

/-- The whole unit ball is in the closed convex hull of the two
saturating slices for every coordinate separately. -/
theorem coordinate_hull (hc : A.model.Cover) (hr : A.Reached S)
    {z : L} (hz : z ∈ S) :
    Metric.closedBall (0 : A.Space S) 1 ⊆
      closure (convexHull ℝ (Numerical.saturated (A.ev S z))) := by
  have h := closure_convexHull_extremePoints (isCompact_closedBall (0 : A.Space S) 1)
    (convex_closedBall _ _)
  rw [← h]
  apply closure_mono
  apply convexHull_mono
  intro v hv
  exact ⟨by simpa using hv.1,extreme_modulus hc hr hv z hz⟩

theorem radius_eq_norm (hc : A.model.Cover) (hr : A.Reached S) (T : A.Space S →L[ℝ] A.Space S) :
    radius T = ‖T‖ := by
  refine le_antisymm (radius_le _) (ContinuousLinearMap.opNorm_le_of_unit_norm
    (radius_nonneg _) ?_)
  intro v hv
  rw [norm_le_iff _ (radius_nonneg _)]
  intro z hz
  exact closure_bound T (A.evaluation_contraction hz)
    (coordinate_hull hc hr hz (by simpa using hv.le))

theorem numerical_index (hc : A.model.Cover) (hr : A.Reached S) (hn : S.Nonempty) :
    Numerical.index (A.Space S) = 1 := by
  obtain ⟨x,hx⟩ := hn
  have hn' : Nontrivial (A.Space S) := nontrivial_of_ne (A.unitVec S) 0 (by
    intro h
    have hh := A.at_unit hx
    rw [h,map_zero] at hh
    exact zero_ne_one hh)
  exact le_antisymm index_le_one (lower_index (fun T hT => by rw [radius_eq_norm hc hr,hT]))

end Cloud

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The normed space of restrictions of affine functions, measured in
the sup norm on the vertices of the given finite hull. -/
abbrev AffineBallSpace (S : Finset E) := (polytope S).Space (vertices S)

theorem affine_index_one {S : Finset E} (hn : S.Nonempty)
    (he : ExtendsEffects (convexHull ℝ (S : Set E))) :
    Numerical.index (AffineBallSpace S) = 1 := by
  apply Cloud.numerical_index ((cover_iff_extendsEffects S).mpr he) .root
  exact vertices_nonempty hn

#print axioms Cloud.extreme_modulus
#print axioms Cloud.radius_eq_norm
#print axioms affine_index_one
end Winter


