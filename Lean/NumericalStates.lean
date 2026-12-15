import NumericalBoundary
import NumericalMilman
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.WeakDual
/-!
The genuine weak-star state space of a real function system. Point
evaluations are precisely the extreme states under finite interpolation.
Every finite set of them spans an exposed simplex.
-/
noncomputable section
open Set
namespace Winter.Numerical
set_option backward.isDefEq.respectTransparency false

namespace States
section Dual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

instance locallyConvex : LocallyConvexSpace ℝ (WeakDual ℝ X) :=
  WeakBilin.locallyConvexSpace (𝕜 := ℝ) (E := StrongDual ℝ X) (F := X)
    (B := topDualPairing ℝ X)

def weakEval (u : X) : StrongDual ℝ (WeakDual ℝ X) :=
  WeakBilin.eval (topDualPairing ℝ X) u

theorem weakEval_surj : Function.Surjective (weakEval (X := X)) :=
  LinearMap.dualEmbedding_surjective (𝕜 := ℝ) (E := StrongDual ℝ X) (F := X)
    (topDualPairing ℝ X)

def WBall (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set (WeakDual ℝ X) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1

theorem wBall_compact : IsCompact (WBall X) := WeakDual.isCompact_closedBall _ _
theorem wBall_convex : Convex ℝ (WBall X) :=
  (convex_closedBall (0 : StrongDual ℝ X) 1).linear_preimage
    (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)).toLinearMap
theorem wBall_iff {p : WeakDual ℝ X} : p ∈ WBall X ↔ ‖p.toStrongDual‖ ≤ 1 := by
  rw [WBall,mem_preimage,Metric.mem_closedBall,dist_zero_right]
end Dual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] (D : X →ₗᵢ[ℝ] C(M,ℝ))

def point (x : M) : WeakDual ℝ X :=
  StrongDual.toWeakDual ((ContinuousMap.evalCLM ℝ x).comp D.toContinuousLinearMap)

def K : Set (WeakDual ℝ X) := closure (convexHull ℝ (range (point D)))

theorem point_apply (x : M) (f : X) : point D x f = D f x := rfl
theorem eval_point (f : X) (x : M) : weakEval f (point D x) = D f x := rfl

theorem continuous_point : Continuous (point D) :=
  WeakDual.continuous_of_continuous_eval (fun u => (D u).continuous)

theorem point_mem (x : M) : point D x ∈ K D := subset_closure
  (subset_convexHull ℝ _ (mem_range_self _))

theorem convex : Convex ℝ (K D) := (convex_convexHull ℝ (range (point D))).closure

theorem point_norm (x : M) : ‖(point D x).toStrongDual‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
  intro u hu
  exact ((D u).norm_coe_le_norm x).trans_eq ((D.norm_map u).trans hu)

theorem ball : K D ⊆ WBall X := by
  apply closure_minimal _ wBall_compact.isClosed
  apply convexHull_min _ wBall_convex
  rintro _ ⟨x,rfl⟩
  exact wBall_iff.mpr (point_norm D x)

theorem compact : IsCompact (K D) :=
  wBall_compact.of_isClosed_subset isClosed_closure (ball D)

theorem bounded {p : WeakDual ℝ X} (hp : p ∈ K D) : ‖p.toStrongDual‖ ≤ 1 :=
  wBall_iff.mp (ball D hp)

theorem between {p : WeakDual ℝ X} (hp : p ∈ K D) {u : X} {a b : ℝ}
    (h : ∀ x, D u x ∈ Icc a b) : p u ∈ Icc a b := by
  have hs : range (point D) ⊆ weakEval u ⁻¹' Icc a b := by
    rintro _ ⟨x,rfl⟩
    exact h x
  exact closure_minimal (convexHull_min hs ((convex_Icc _ _).linear_preimage (weakEval u).toLinearMap))
    (isClosed_Icc.preimage (weakEval u).continuous) hp

theorem normalized {e : X} (h1 : D e = 1) {p : WeakDual ℝ X} (hp : p ∈ K D) :
    p e = 1 := by
  have h := between D hp (u := e) (a := 1) (b := 1) (by simp [h1])
  exact le_antisymm h.2 h.1

theorem state_iff [Nonempty M] {e : X} (h1 : D e = 1) (p : WeakDual ℝ X) :
    p ∈ K D ↔ ‖p.toStrongDual‖ ≤ 1 ∧ p e = 1 := by
  refine ⟨fun h => ⟨bounded D h,normalized D h1 h⟩,?_⟩
  rintro ⟨hn,he⟩
  by_contra hp
  obtain ⟨l,t,hl,ht⟩ := geometric_hahn_banach_closed_point (convex D) isClosed_closure hp
  obtain ⟨f,rfl⟩ := weakEval_surj l
  let g : X := f + ‖f‖ • e
  have hv (x : M) : D f x ≤ t := (hl _ (point_mem D x)).le
  have hm (x : M) : -‖f‖ ≤ D f x :=
    (abs_le.mp (show |D f x| ≤ ‖f‖ by
      rw [← Real.norm_eq_abs]; exact ((D f).norm_coe_le_norm x).trans_eq (D.norm_map f))).1
  have ht' : 0 ≤ t+‖f‖ := by
    obtain ⟨x⟩ := ‹Nonempty M›
    linarith [hm x,hv x]
  have hg : ‖g‖ ≤ t+‖f‖ := by
    rw [← D.norm_map,ContinuousMap.norm_le _ ht']
    intro x
    unfold g
    rw [Real.norm_eq_abs,abs_le,map_add,map_smul,h1,ContinuousMap.add_apply,
      ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul]
    constructor <;> linarith [hm x,hv x]
  have hpg : p g ≤ t+‖f‖ := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact (p.toStrongDual.le_opNorm g).trans ((mul_le_of_le_one_left (norm_nonneg _) hn).trans hg)
  change t < p f at ht
  unfold g at hpg
  rw [map_add,map_smul,smul_eq_mul,he] at hpg
  linarith

theorem extreme_subset : (K D).extremePoints ℝ ⊆ range (point D) :=
  milman (isCompact_range (continuous_point D)) (compact D)
def Interpolates : Prop :=
  ∀ s : Set M, s.Finite → ∀ f : s → ℝ, (∀ x, |f x| ≤ 1) →
    ∃ u : X, ‖u‖ ≤ 1 ∧ (∀ x : s, D u x = f x) ∧ (∀ x ∉ s, |D u x| < 1)

theorem of_finite {E : Submodule ℝ C(M,ℝ)} (h : FiniteInterpolation E) :
    Interpolates E.subtypeₗᵢ := by
  intro s hs f hf
  obtain ⟨u,hu,hn,he,ht⟩ := h s hs f hf
  exact ⟨⟨u,hu⟩,hn,he,ht⟩

variable (hi : Interpolates D)
include hi

theorem independent : LinearIndependent ℝ (point D) := by
  classical
  rw [linearIndependent_iff']
  intro s g h i hsi
  let f (x : (s : Set M)) : ℝ := if x.val = i then 1 else 0
  obtain ⟨u,_,hu,_⟩ := hi s s.finite_toSet f (by intro x; unfold f; split <;> simp)
  have h' := congrArg (weakEval u) h
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i hsi] at h'
  · have hu' : D u i = 1 := by simpa [f] using hu ⟨i,hsi⟩
    rwa [map_smul,eval_point,hu',smul_eq_mul,mul_one] at h'
  intro j hj hj'
  have hu' : D u j = 0 := by simpa [f,hj'] using hu ⟨j,hj⟩
  rw [map_smul,eval_point,hu',smul_zero]

theorem affine_independent : AffineIndependent ℝ (point D) :=
  (independent D hi).affineIndependent ℝ

theorem finite_exposed {s : Set M} (hs : s.Finite) :
    IsExposed ℝ (K D) (convexHull ℝ (point D '' s)) := by
  rcases s.eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h,image_empty,convexHull_empty]
    exact isExposed_empty
  obtain ⟨u,hn,hu,ht⟩ := hi s hs (fun _ => 1) (by simp)
  let F := (weakEval u).toExposed (K D)
  have hF : IsExposed ℝ (K D) F := ContinuousLinearMap.toExposed.isExposed
  have hsub : point D '' s ⊆ F := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨point_mem D x,fun y hy => ?_⟩
    rw [eval_point,show D u x = 1 from hu ⟨x,hx⟩]
    have h : ‖y.toStrongDual u‖ ≤ 1 :=
      (y.toStrongDual.le_opNorm u).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (bounded D hy)).trans hn)
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hext : F.extremePoints ℝ ⊆ point D '' s := by
    intro z hz
    have hk := hF.isExtreme.extremePoints_subset_extremePoints hz
    obtain ⟨x,rfl⟩ := extreme_subset D hk
    have h₁ : weakEval u (point D p) ≤ weakEval u (point D x) :=
      hz.1.2 _ (point_mem D p)
    rw [eval_point,eval_point,show D u p = 1 from hu ⟨p,hp⟩] at h₁
    exact ⟨x,by
      by_contra h
      exact (ht x h).not_ge (h₁.trans (le_abs_self _)),rfl⟩
  have he : convexHull ℝ (point D '' s) = F := by
    apply (convexHull_min hsub (hF.convex (convex D))).antisymm
    calc
      F = closure (convexHull ℝ (F.extremePoints ℝ)) :=
        (closure_convexHull_extremePoints (hF.isCompact (compact D)) (hF.convex (convex D))).symm
      _ ⊆ convexHull ℝ (point D '' s) := closure_minimal
        (convexHull_mono hext) ((hs.image _).isClosed_convexHull ℝ)
  rw [he]
  exact hF

theorem extreme_eq : (K D).extremePoints ℝ = range (point D) := by
  apply (extreme_subset D).antisymm
  rintro _ ⟨x,rfl⟩
  apply exposedPoints_subset_extremePoints
  rw [mem_exposedPoints_iff_exposed_singleton]
  simpa using finite_exposed D hi (finite_singleton x)

theorem embedded : Topology.IsClosedEmbedding (point D) :=
  (continuous_point D).isClosedEmbedding (independent D hi).injective

def boundaryHomeomorph (h : Interpolates D) : M ≃ₜ (K D).extremePoints ℝ := by
  rw [extreme_eq D h]
  exact (embedded D h).isEmbedding.toHomeomorph

#print axioms state_iff
#print axioms independent
#print axioms finite_exposed
#print axioms extreme_eq
#print axioms boundaryHomeomorph
end States
end Winter.Numerical
