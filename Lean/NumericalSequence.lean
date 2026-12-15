import NumericalSimultaneous
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Piecewise
/-!
A Banach-space construction for lifting finite systems of scalar
constraints. A sequence together with its limit is represented by a
continuous function on the one-point compactification of the naturals.
The norm is the maximum of the sup norm of the sequence and the scalar
observations at its limit. Replacing just one term preserves that limit.
-/
noncomputable section
open Set Filter
open scoped Topology OnePoint
namespace Winter.Numerical
variable {I Y : Type*} [Fintype I] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable (q : I → StrongDual ℝ Y)

def seqConstraint : C(OnePoint ℕ,Y) × (I → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.snd _ _ _ -
    ((ContinuousLinearMap.pi q).comp (ContinuousMap.evalCLM ℝ ∞)).comp
      (ContinuousLinearMap.fst _ _ _)

abbrev SeqGraph := ↥(LinearMap.ker (seqConstraint q).toLinearMap)

namespace SeqGraph

instance [CompleteSpace Y] : CompleteSpace (SeqGraph q) :=
  (seqConstraint q).isClosed_ker.isComplete.completeSpace_coe

def R : SeqGraph q →L[ℝ] C(OnePoint ℕ,Y) :=
  (ContinuousLinearMap.fst _ _ _).comp (LinearMap.ker (seqConstraint q).toLinearMap).subtypeL

def L : SeqGraph q →L[ℝ] Y := (ContinuousMap.evalCLM ℝ ∞).comp (R q)

def Q (i : I) : StrongDual ℝ (SeqGraph q) := (q i).comp (L q)

def graph : C(OnePoint ℕ,Y) →L[ℝ] SeqGraph q :=
  ((ContinuousLinearMap.id ℝ _).prod
    ((ContinuousLinearMap.pi q).comp (ContinuousMap.evalCLM ℝ ∞))).codRestrict _ (by
    intro x
    change (fun i => q i (x ∞)) - (fun i => q i (x ∞)) = 0
    exact sub_self _)

private def constSeq : Y →L[ℝ] C(OnePoint ℕ,Y) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const _
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (by
      intro y
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _ => le_rfl))

def C : Y →L[ℝ] SeqGraph q := (graph q).comp constSeq

omit [Fintype I] in
@[simp] theorem LC (y : Y) : L q (C q y) = y := rfl

omit [Fintype I] in
theorem Q_apply (i : I) (x : SeqGraph q) : Q q i x = q i (L q x) := rfl

omit [Fintype I] in
theorem norm_L_le (x : SeqGraph q) : ‖L q x‖ ≤ ‖R q x‖ :=
  (R q x).norm_coe_le_norm ∞

omit [Fintype I] in
@[simp] theorem R_C (y : Y) : ‖R q (C q y)‖ = ‖y‖ :=
  le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _ => le_rfl))
    (norm_L_le q (C q y))

omit [Fintype I] in
theorem snd_eq (x : SeqGraph q) : x.val.2 = fun i => Q q i x :=
  sub_eq_zero.mp x.property

theorem norm_eq (x : SeqGraph q) : ‖x‖ = max ‖R q x‖ ‖fun i => Q q i x‖ := by
  rw [← snd_eq]
  exact Prod.norm_def x.val

theorem norming : Norming (R q) (Q q) := by
  intro x b
  rw [norm_eq,max_le_iff]
  exact and_congr_right fun h => by
    rw [pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)]
    simp only [Real.norm_eq_abs]

theorem cube (h : ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → ∃ x : Y, ‖x‖ ≤ 1 ∧ ∀ i, q i x = y i) :
    CubeApprox (Q q) := by
  intro y hy ε hε
  obtain ⟨x,hx,hx'⟩ := h y hy
  refine ⟨C q x, (norming q _ _).mpr ⟨by rwa [R_C],?_⟩,?_⟩
  · intro i
    rw [Q_apply,LC,hx']
    exact hy i
  intro i
  rw [Q_apply,LC,hx',sub_self,abs_zero]
  exact hε.le

instance [Nontrivial Y] : Nontrivial (SeqGraph q) := by
  have h : Function.Surjective (L q) := fun y => ⟨C q y,rfl⟩
  exact h.nontrivial

omit [Fintype I] in
theorem R_injective : Function.Injective (R q) := by
  intro x y h
  apply Subtype.ext
  refine Prod.ext h ?_
  rw [snd_eq,snd_eq]
  funext i
  change q i (R q x ∞) = q i (R q y ∞)
  rw [h]

omit [Fintype I] in
theorem R_surjective : Function.Surjective (R q) := fun f => ⟨graph q f,rfl⟩

omit [Fintype I] in
theorem tendsto_L (x : SeqGraph q) :
    Tendsto (fun n : ℕ => R q x n) atTop (𝓝 (L q x)) := by
  have h := ((OnePoint.continuous_iff _).mp (R q x).continuous).1
  rw [coclosedCompact_eq_cocompact,cocompact_eq_atTop] at h
  exact h



omit [Fintype I] in
theorem norm_R_iff (x : SeqGraph q) {b : ℝ} (hb : 0 ≤ b) :
    ‖R q x‖ ≤ b ↔ ∀ n : ℕ, ‖R q x n‖ ≤ b := by
  rw [ContinuousMap.norm_le _ hb]
  refine ⟨fun h n => h n,fun h p => ?_⟩
  exact OnePoint.denseRange_coe.induction_on (p := fun z => ‖R q x z‖ ≤ b) p
    (isClosed_le (R q x).continuous.norm continuous_const) h

open scoped Classical

private theorem clopen_term (n : ℕ) : IsClopen {(n : OnePoint ℕ)} := by
  have ho := OnePoint.isOpen_image_coe.mpr (isOpen_discrete ({n} : Set ℕ))
  exact ⟨isClosed_singleton,by simpa using ho⟩

def replaceAt (n : ℕ) (x : SeqGraph q) (y : Y) : SeqGraph q :=
  graph q ⟨fun p => if p = (n : OnePoint ℕ) then y else R q x p, by
    apply continuous_if _ continuous_const.continuousOn (R q x).continuous.continuousOn
    change ∀ a ∈ frontier {(n : OnePoint ℕ)}, _ = _
    rw [(clopen_term n).frontier_eq]
    simp⟩

omit [Fintype I] in
theorem R_replace (n : ℕ) (x : SeqGraph q) (y : Y) (p : OnePoint ℕ) :
    R q (replaceAt q n x y) p = if p = (n : OnePoint ℕ) then y else R q x p := rfl

omit [Fintype I] in
theorem L_replace (n : ℕ) (x : SeqGraph q) (y : Y) :
    L q (replaceAt q n x y) = L q x := by
  change R q (replaceAt q n x y) ∞ = R q x ∞
  rw [R_replace,if_neg (OnePoint.infty_ne_coe _)]

omit [Fintype I] in
theorem replace_self (n : ℕ) (x : SeqGraph q) : replaceAt q n x (R q x n) = x := by
  apply R_injective q
  ext p
  rw [R_replace]
  split
  · subst p
    rfl
  rfl

omit [Fintype I] in
theorem replace_combo (n : ℕ) (x : SeqGraph q) (y z : Y) {a b : ℝ} (h : a+b = 1) :
    replaceAt q n x (a • y + b • z) = a • replaceAt q n x y + b • replaceAt q n x z := by
  apply R_injective q
  ext p
  rw [map_add,map_smul,map_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    ContinuousMap.smul_apply,R_replace,R_replace,R_replace]
  split
  · rfl
  rw [← add_smul,h,one_smul]

theorem replace_ball (n : ℕ) {x : SeqGraph q} (hx : ‖x‖ ≤ 1) {y : Y} (hy : ‖y‖ ≤ 1) :
    ‖replaceAt q n x y‖ ≤ 1 := by
  obtain ⟨h,h'⟩ := (norming q _ _).mp hx
  apply (norming q _ _).mpr
  constructor
  · rw [ContinuousMap.norm_le _ zero_le_one]
    intro p
    rw [R_replace]
    split
    · exact hy
    exact ((R q x).norm_coe_le_norm p).trans h
  intro i
  rw [Q_apply,L_replace]
  exact h' i

def termEval (n : ℕ) (f : StrongDual ℝ Y) : StrongDual ℝ (SeqGraph q) :=
  f.comp ((ContinuousMap.evalCLM ℝ (n : OnePoint ℕ)).comp (R q))

theorem term_hull (n : ℕ) {f : StrongDual ℝ Y}
    (hh : Metric.closedBall (0:Y) 1 ⊆ convexHull ℝ (saturated f))
    {x : SeqGraph q} (hx : ‖x‖ ≤ 1) :
    x ∈ convexHull ℝ (saturated (termEval q n f)) := by
  let U := convexHull ℝ (saturated (termEval q n f))
  have hc : Convex ℝ (replaceAt q n x ⁻¹' U) := by
    intro y hy z hz a b ha hb hab
    change replaceAt q n x _ ∈ U
    rw [replace_combo q n x y z hab]
    exact convex_convexHull ℝ _ hy hz ha hb hab
  have hs : saturated f ⊆ replaceAt q n x ⁻¹' U := by
    intro y hy
    apply subset_convexHull ℝ _
    refine ⟨replace_ball q n hx hy.1,?_⟩
    change |f (R q (replaceAt q n x y) n)| = 1
    rw [R_replace,if_pos rfl]
    exact hy.2
  have hr : ‖R q x n‖ ≤ 1 :=
    ((R q x).norm_coe_le_norm _).trans (((norming q _ _).mp hx).1)
  have hm : replaceAt q n x (R q x n) ∈ U :=
    convexHull_min hs hc (hh (by simpa using hr))
  rwa [replace_self] at hm

theorem base {J : Type*} (f : J → StrongDual ℝ Y) (hf : ∀ j, ‖f j‖ ≤ 1)
    (hn : ∀ y : Y, ∀ b : ℝ, 0 ≤ b → (∀ j, |f j y| ≤ b) → ‖y‖ ≤ b)
    (hh : ∀ j, Metric.closedBall (0:Y) 1 ⊆ convexHull ℝ (saturated (f j)))
    (T : SeqGraph q →L[ℝ] SeqGraph q) : ‖(R q).comp T‖ ≤ radius T := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (radius_nonneg _)
  intro x hx
  change ‖R q (T x)‖ ≤ radius T
  rw [norm_R_iff q _ (radius_nonneg _)]
  intro n
  apply hn _ _ (radius_nonneg T)
  intro j
  have h : ‖termEval q n (f j)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro y hy
    have he : ‖R q y n‖ ≤ 1 :=
      ((R q y).norm_coe_le_norm n).trans (((norming q _ _).mp hy.le).1)
    exact ((f j).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) he).trans (hf j))
  exact closure_bound T h (subset_closure (term_hull q n (hh j) hx.le))

#print axioms LC
#print axioms norming
#print axioms cube
#print axioms tendsto_L
#print axioms term_hull
#print axioms base
end SeqGraph
end Winter.Numerical

