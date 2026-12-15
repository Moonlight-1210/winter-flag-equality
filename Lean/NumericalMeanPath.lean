import NumericalMeanFive
import NumericalContinuity

/-!
A single path on forty copies of the interval and five isolated
coordinates. The perturbation of the two mean vectors is scaled by
the path parameter along with the main perturbation. Consequently
the numerical index is 1 at the initial point, while every positive
parameter still has the strict interpolation property.
-/
noncomputable section
open Set MeasureTheory
namespace Winter.Numerical
set_option backward.isDefEq.respectTransparency false

namespace MeanGraph
variable {M I J Y : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    [Fintype J] [Fintype I] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Y →ₗᵢ[ℝ] (J → ℝ)) (q p : I → StrongDual ℝ Y)

def changeObs : MeanGraph μ D q →L[ℝ] MeanGraph μ D p :=
  ((L μ D q).prod ((R μ D q).prod ((ContinuousLinearMap.pi p).comp
    (L μ D q)))).codRestrict _ (by
    intro x
    exact (pack μ D p (L μ D q x) (R μ D q x)
      (fun j => congrFun (coordinates μ D q x).1.symm j)).property)

omit [Fintype I] in
theorem change_inverse (x : MeanGraph μ D q) :
    changeObs μ D p q (changeObs μ D q p x) = x := by
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext rfl (coordinates μ D q x).2.symm)

theorem change_bound {b : ℝ} (hb : 0 ≤ b)
    (he : ∀ i y, |p i y - q i y| ≤ b*‖y‖) (x : MeanGraph μ D q) :
    ‖changeObs μ D q p x‖ ≤ (1+b)*‖x‖ := by
  obtain ⟨h₀,h₁⟩ := (norming μ D q _ _).mp (le_refl ‖x‖)
  apply (norming μ D p _ _).mpr
  rw [add_mul,one_mul]
  refine ⟨h₀.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro i
  let y := L μ D q x
  change |p i y| ≤ _
  rw [show p i y = q i y + (p i y - q i y) by ring]
  apply (abs_add_le _ _).trans
  exact add_le_add (h₁ i) ((he i y).trans
    (mul_le_mul_of_nonneg_left ((norm_L_le μ D q x).trans h₀) hb))

variable [Nontrivial Y]

theorem affine_path (f g : I → StrongDual ℝ Y) :
    Continuous (fun t : ℝ => index (MeanGraph μ D (fun i => f i + t • g i))) := by
  let r (t : ℝ) (i : I) := f i + t • g i
  let G := ContinuousLinearMap.pi g
  let a (s t : ℝ) := 1 + |t-s| * ‖G‖
  refine continuous_index (fun t => MeanGraph μ D (r t))
    (fun s t => changeObs μ D (r s) (r t))
    (fun s t => change_inverse μ D (r s) (r t)) a
    (fun _ _ => le_add_of_nonneg_right (by positivity)) (by simp [a]) ?_ ?_
  · unfold a
    fun_prop
  intro s t x
  apply change_bound μ D (r s) (r t) (by positivity) _ x
  intro i y
  have h : |g i y| ≤ ‖G‖*‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (G y) i).trans (G.le_opNorm y)
  have he : r t i y - r s i y = (t-s)*g i y := by
    change f i y + t*g i y - (f i y + s*g i y) = _
    ring
  rw [he,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem redundant [T2Space M] [μ.OuterRegular] [NullSingletonClass μ]
    (h : ∀ i y, |q i y| ≤ ‖y‖) : index (MeanGraph μ D q) = 1 := by
  apply le_antisymm index_le_one
  apply lower_index
  intro T hT
  rw [← hT]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (radius_nonneg _)
  intro x hx
  have h₀ : ‖R μ D q (T x)‖ ≤ radius T := by
    have h₁ := ((R μ D q).comp T).le_opNorm x
    rw [hx,mul_one] at h₁
    exact h₁.trans (base μ D q T)
  exact (norming μ D q _ _).mpr ⟨h₀,
    fun i => (h i _).trans ((norm_L_le μ D q _).trans h₀)⟩

end MeanGraph

namespace Five

def start (i : Fin 5) : StrongDual ℝ (Y × Y) :=
  (weight i).comp (ContinuousLinearMap.fst ℝ Y Y)

def path (s : ℝ) (i : Fin 5) : StrongDual ℝ (Y × Y) :=
  start i + s • (adjust 1 i - start i)

abbrev Curve (s : ℝ) := MeanGraph U D (path s)

theorem path_one : path 1 = adjust 1 := by
  funext i
  simp [path]

theorem path_zero : path 0 = start := by
  funext i
  simp [path]

theorem path_apply (s : ℝ) (i : Fin 5) (x y : Y) :
    path s i (x,y) = weight i x + s *
      (q i x + 1/100000 * (weight i x - weight i y) - weight i x) := by
  change weight i x + s * (adjust 1 i (x,y) - weight i x) = _
  rw [adjust_one]

theorem path_unital (s : ℝ) : MeanGraph.Unital U D (path s) := by
  apply MeanGraph.unital _ _ _ (core 1,core 1)
  · rw [Prod.norm_def,max_self,core_norm]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => by simp)
  · intro j
    exact D_core 1 j
  intro i
  simp [path_apply,q_core,weight_core]

theorem path_cube {s : ℝ} (hs : 0 < s) : MeanGraph.StrictCube (path s) := by
  intro w hw
  let a := 1+s/50000
  have ha : 1 < a := lt_add_of_pos_right _ (by positivity)
  have ha' := zero_lt_one.trans ha
  let v := a⁻¹ • w
  have hv : ‖v‖ < 1 := by
    have hw' : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      (by simpa only [Real.norm_eq_abs] using hw)
    unfold v
    rw [norm_smul_of_nonneg (inv_pos.mpr ha').le]
    exact (mul_le_of_le_one_right (inv_pos.mpr ha').le hw').trans_lt (inv_lt_one_of_one_lt₀ ha)
  refine ⟨(core v,core (-v)),?_,?_⟩
  · rw [Prod.norm_def,core_norm,core_norm,norm_neg,max_self]
    exact hv
  intro i
  rw [path_apply,q_core,weight_core,weight_core,Pi.neg_apply]
  calc
    _ = a * v i := by unfold a; ring
    _ = w i := by unfold v; rw [Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ ha'.ne']

theorem continuous_path : Continuous (fun s : ℝ => index (Curve s)) :=
  MeanGraph.affine_path U D start (fun i => adjust 1 i - start i)

theorem path_initial : index (Curve 0) = 1 := by
  unfold Curve
  rw [path_zero]
  apply MeanGraph.redundant
  intro i y
  exact (weight_le i _).trans (_root_.norm_fst_le y)

theorem path_final : index (Curve 1) ≤ 28/59 := by
  unfold Curve
  rw [path_one]
  exact index_upper

theorem continuum {r : ℝ} (hl : 28/59 ≤ r) (hr : r < 1) :
    ∃ s ∈ Ioc (0:ℝ) 1, MeanGraph.Unital U D (path s) ∧ MeanGraph.StrictData U D (path s) ∧
      index (Curve s) = r := by
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' zero_le_one continuous_path.continuousOn
    (show r ∈ Icc _ _ from ⟨path_final.trans hl,hr.le.trans_eq path_initial.symm⟩)
  have hp : 0 < s := hs.1.lt_of_ne (by
    intro h
    subst s
    exact hr.ne (he.symm.trans path_initial))
  exact ⟨s,⟨hp,hs.2⟩,path_unital s,MeanGraph.strict U D _ (path_cube hp),he⟩

#print axioms MeanGraph.affine_path
#print axioms path_unital
#print axioms path_cube
#print axioms continuous_path
#print axioms path_initial
#print axioms continuum
end Five
end Winter.Numerical
