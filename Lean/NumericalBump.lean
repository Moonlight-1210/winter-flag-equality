import NumericalBall
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact

/-!
A two-point interpolation argument for continuous functions equipped with
an auxiliary vector-valued constraint. The perturbation gives an exact
convex decomposition of every point in the open ball. It uses no measure
representation of a norming functional or of an operator coordinate.
-/
noncomputable section
open Set
namespace Winter.Numerical
variable {X Y M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace M] [CompactSpace M]

/-- The operator is uniformly small on functions dominated by a
sufficiently localized continuous peak at the given point. -/
def SmallPeaks (L : C(M,ℝ) →L[ℝ] Y) : Prop :=
  ∀ (p : M) (δ : ℝ), 0 < δ → ∃ b : C(M,ℝ), b p = 1 ∧
    (∀ y, b y ∈ Icc (0:ℝ) 1) ∧
    ∀ u : C(M,ℝ), (∀ y, 0 ≤ u y ∧ u y ≤ b y) → ‖L u‖ ≤ δ

omit [CompactSpace M] in
private theorem tilt_peak {L : C(M,ℝ) →L[ℝ] Y} (hl : SmallPeaks L)
    (F : C(M,ℝ)) (p : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : C(M,ℝ), b p = 1 ∧ ‖L b‖ ≤ ε/2 ∧ ∀ y,
      b y ∈ Icc (0:ℝ) 1 ∧ b y * |F y - F p| ≤ (1-b y)*ε := by
  obtain ⟨a,ha,hb,hl'⟩ := hl p (ε/2) (by positivity)
  let b : C(M,ℝ) := ⟨fun y => a y*ε/(ε+|F y - F p|),by
    apply Continuous.div
    · fun_prop
    · fun_prop
    intro y
    exact ne_of_gt (by positivity)⟩
  have h (y : M) : 0 ≤ b y ∧ b y ≤ a y := by
    have hy := (hb y).1
    change 0 ≤ a y*ε/(ε+|F y - F p|) ∧ a y*ε/(ε+|F y - F p|) ≤ a y
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hy)⟩
  refine ⟨b,by simp [b,ha,hε.ne'],hl' b h,fun y => ⟨⟨(h y).1,(h y).2.trans (hb y).2⟩,?_⟩⟩
  have he : b y * (ε+|F y-F p|) = a y*ε := div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right (hb y).2 hε.le]

private theorem scalar_tilt {f m t b ε : ℝ}
    (hf : |f| ≤ 1-ε) (ht : |t| ≤ 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hd : b*|f-m| ≤ (1-b)*ε) : |f+(t-m)*b| ≤ 1 := by
  rw [show f+(t-m)*b = (1-b)*f + b*t + b*(f-m) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg (sub_nonneg.mpr hb.2)]
  linarith [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hb.2),
    mul_le_mul_of_nonneg_left ht hb.1]

variable {R : X →L[ℝ] C(M,ℝ)} {Q : X →L[ℝ] Y} {L : C(M,ℝ) →L[ℝ] Y}
    (hnorm : ∀ x : X, ‖x‖ = max ‖R x‖ ‖Q x‖)
    (hsurj : Function.Surjective R) (hfactor : ∀ x, Q x = L (R x)) (hl : SmallPeaks L)

def coordinate (R : X →L[ℝ] C(M,ℝ)) (p : M) : StrongDual ℝ X :=
  (ContinuousMap.evalCLM ℝ p).comp R

include hnorm hsurj hfactor hl

/-- At any interior point, a single affine line in the graph ball
realizes the whole interval of prescribed values at p. -/
theorem peak_line (p : M) {x : X} (hx : ‖x‖ < 1) :
    ∃ z : X, ∀ t : ℝ, |t| ≤ 1 →
      ‖x + (t - R x p) • z‖ ≤ 1 ∧ R (x + (t - R x p) • z) p = t := by
  let ε := 1-‖x‖
  have he : 0 < ε := sub_pos.mpr hx
  have hb (y : M) : |R x y| ≤ 1-ε := by
    rw [← Real.norm_eq_abs,show 1-ε = ‖x‖ by unfold ε; ring]
    exact ((R x).norm_coe_le_norm y).trans ((le_max_left _ _).trans_eq (hnorm x).symm)
  obtain ⟨b,hp,hq,ht⟩ := tilt_peak hl (R x) p he
  obtain ⟨z,rfl⟩ := hsurj b
  refine ⟨z,fun t ht' => ?_⟩
  constructor
  · rw [hnorm,max_le_iff]
    constructor
    · rw [map_add,map_smul,(ContinuousMap.norm_le _ zero_le_one)]
      intro y
      rw [Real.norm_eq_abs,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
      exact scalar_tilt (hb y) ht' (ht y).1 (ht y).2
    have h₁ : ‖Q x‖ ≤ ‖x‖ := (le_max_right _ _).trans_eq (hnorm x).symm
    have h₂ : ‖Q z‖ ≤ ε/2 := by rw [hfactor]; exact hq
    have hm : |t-R x p| ≤ 2 := by linarith [abs_sub t (R x p),hb p]
    rw [map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    have h₃ := mul_le_mul hm h₂ (norm_nonneg _) (by norm_num)
    unfold ε at *
    linarith
  rw [map_add,map_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,hp]
  ring

theorem open_hull (p : M) {x : X} (hx : ‖x‖ < 1) :
    x ∈ convexHull ℝ (saturated (coordinate R p)) := by
  obtain ⟨z,hz⟩ := peak_line hnorm hsurj hfactor hl p hx
  let m := R x p
  have hm : -1 ≤ m ∧ m ≤ 1 := abs_le.mp (by
    rw [← Real.norm_eq_abs]
    exact ((R x).norm_coe_le_norm p).trans
      (((le_max_left _ _).trans_eq (hnorm x).symm).trans hx.le))
  have hv (t : ℝ) (ht : |t| = 1) : x+(t-m) • z ∈ saturated (coordinate R p) := by
    have h := hz t ht.le
    refine ⟨h.1,?_⟩
    change |R (x+(t-R x p) • z) p| = 1
    rw [h.2,ht]
  have h := convex_convexHull ℝ (saturated (coordinate R p))
    (subset_convexHull ℝ _ (hv 1 abs_one)) (subset_convexHull ℝ _ (hv (-1) (by norm_num)))
    (show 0 ≤ (1+m)/2 by linarith) (show 0 ≤ (1-m)/2 by linarith) (by ring)
  exact (show ((1+m)/2) • (x+(1-m) • z) + ((1-m)/2) • (x+(-1-m) • z) = x by module) ▸ h

theorem closed_hull (p : M) {x : X} (hx : ‖x‖ ≤ 1) :
    x ∈ closure (convexHull ℝ (saturated (coordinate R p))) := by
  have h : Metric.ball (0:X) 1 ⊆ convexHull ℝ (saturated (coordinate R p)) := by
    intro y hy
    exact open_hull hnorm hsurj hfactor hl p (by simpa using hy)
  have hh := closure_mono h
  rw [closure_ball (0:X) one_ne_zero] at hh
  exact hh (by simpa using hx)

theorem base_estimate (T : X →L[ℝ] X) : ‖R.comp T‖ ≤ radius T := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (radius_nonneg _)
  intro x hx
  rw [ContinuousMap.norm_le _ (radius_nonneg _)]
  intro p
  have hc : ‖coordinate R p‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro z hz
    exact ((R z).norm_coe_le_norm p).trans
      ((le_max_left _ _).trans_eq ((hnorm z).symm.trans hz))
  rw [Real.norm_eq_abs]
  exact closure_bound T hc (closed_hull hnorm hsurj hfactor hl p hx.le)

#print axioms peak_line
#print axioms open_hull
#print axioms base_estimate
end Winter.Numerical



