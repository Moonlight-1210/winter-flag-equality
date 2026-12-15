import NumericalMeanGraph
import NumericalFive
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
Forty interval copies and five isolated points. A unital real Banach
space with strict interpolation on every finite subset has numerical
index at most 28/59. The graph conditions involve actual integrals over
the unit interval with its usual volume probability.
-/
noncomputable section
open Set MeasureTheory WithLp
namespace Winter.Numerical
set_option backward.isDefEq.respectTransparency false

section Blocks
variable {J Z : Type} [Fintype J] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem sign_sum {a b r : ℝ} (hp : |a + b| ≤ r) (hm : |-a+b| ≤ r) :
    |a| + |b| ≤ r := by
  rw [abs_le] at hp hm
  rw [abs_eq_max_neg,abs_eq_max_neg]
  rcases max_choice a (-a) with h|h <;> rcases max_choice b (-b) with k|k <;>
    rw [h,k] <;> linarith

def diamondEmbed [Nonempty J] (D : Z →ₗᵢ[ℝ] (J → ℝ)) : Diamond Z →ₗᵢ[ℝ] (Bool × J → ℝ) :=
  let f (x : Diamond Z) (j : Bool × J) := (if j.1 then x.fst else -x.fst) + D x.snd j.2
  { toFun := f
    map_add' := by
      intro x y
      funext j
      simp only [f,add_fst,add_snd,map_add,Pi.add_apply]
      split <;> ring
    map_smul' := by
      intro a x
      funext j
      simp only [f,smul_fst,smul_snd,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      split <;> ring
    norm_map' := by
      intro x
      change ‖f x‖ = ‖x‖
      rw [prod_norm_eq_of_L1,Real.norm_eq_abs]
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        rw [Real.norm_eq_abs]
        apply (abs_add_le _ _).trans
        have he : |(if j.1 then x.fst else -x.fst)| = |x.fst| := by split <;> simp
        rw [he,← Real.norm_eq_abs]
        exact add_le_add le_rfl ((norm_le_pi_norm _ j.2).trans_eq (D.norm_map _))
      have hv (j : J) : |x.fst| + |D x.snd j| ≤ ‖f x‖ := by
        apply sign_sum
        · simpa [f,Real.norm_eq_abs] using norm_le_pi_norm (f x) (true,j)
        simpa [f,Real.norm_eq_abs] using norm_le_pi_norm (f x) (false,j)
      obtain ⟨j⟩ := ‹Nonempty J›
      have h₀ : 0 ≤ ‖f x‖ - |x.fst| := by linarith [hv j,abs_nonneg (D x.snd j)]
      rw [add_comm,← le_sub_iff_add_le,← D.norm_map x.snd,pi_norm_le_iff_of_nonneg h₀]
      intro k
      rw [Real.norm_eq_abs]
      linarith [hv k] }

def pairEmbed (D : Z →ₗᵢ[ℝ] (J → ℝ)) : Z × Z →ₗᵢ[ℝ] (Bool × J → ℝ) :=
  let f (x : Z × Z) (j : Bool × J) := if j.1 then D x.1 j.2 else D x.2 j.2
  { toFun := f
    map_add' := by intro x y; funext j; simp [f]; split <;> rfl
    map_smul' := by intro a x; funext j; simp [f]
    norm_map' := by
      intro x
      change ‖f x‖ = ‖x‖
      rw [Prod.norm_def,← D.norm_map x.1,← D.norm_map x.2]
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        unfold f
        split
        · exact (norm_le_pi_norm _ _).trans (le_max_left _ _)
        exact (norm_le_pi_norm _ _).trans (le_max_right _ _)
      rw [max_le_iff,pi_norm_le_iff_of_nonneg (norm_nonneg _),
        pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      exact ⟨fun j => norm_le_pi_norm (f x) (true,j),fun j => norm_le_pi_norm (f x) (false,j)⟩ }

end Blocks

namespace Five

abbrev J := Bool × Bool × Bool × Fin 5

def D : Y × Y →ₗᵢ[ℝ] (J → ℝ) :=
  pairEmbed (diamondEmbed (diamondEmbed (LinearIsometry.id : (Fin 5 → ℝ) →ₗᵢ[ℝ] (Fin 5 → ℝ))))

def weight (i : Fin 5) : StrongDual ℝ Y :=
  { toFun := fun x => x.snd.snd i
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; rfl
    cont := by fun_prop }

def adjust (s : ℝ) (i : Fin 5) : StrongDual ℝ (Y × Y) :=
  let a := (weight i).comp (ContinuousLinearMap.fst ℝ Y Y)
  let b := (weight i).comp (ContinuousLinearMap.snd ℝ Y Y)
  let c := (q i).comp (ContinuousLinearMap.fst ℝ Y Y)
  a + s • (c-a) + (1/100000 : ℝ) • (a-b)

theorem adjust_apply (s : ℝ) (i : Fin 5) (y : Y × Y) :
    adjust s i y = weight i y.1 + s * (q i y.1 - weight i y.1) +
      1/100000 * (weight i y.1 - weight i y.2) := rfl

theorem adjust_one (i : Fin 5) (y : Y × Y) :
    adjust 1 i y = q i y.1 + 1/100000 * (weight i y.1 - weight i y.2) := by
  rw [adjust_apply]
  ring

theorem adjust_diag (i : Fin 5) (y : Y) : adjust 1 i (y,y) = q i y := by
  simp [adjust_one]

theorem weight_le (i : Fin 5) (y : Y) : |weight i y| ≤ ‖y‖ := by
  change |y.snd.snd i| ≤ ‖pt y.fst y.snd.fst y.snd.snd‖
  rw [norm_pt,← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans (le_add_of_nonneg_left (by positivity))

def core (v : Fin 5 → ℝ) : Y := pt 0 0 v

theorem q_core (i : Fin 5) (v : Fin 5 → ℝ) : q i (core v) = v i := by
  fin_cases i <;> simp [core,q0,q1,q2,q3,q4]

theorem weight_core (i : Fin 5) (v : Fin 5 → ℝ) : weight i (core v) = v i := rfl

theorem core_norm (v : Fin 5 → ℝ) : ‖core v‖ = ‖v‖ := by simp [core,norm_pt]

theorem D_core (v : Fin 5 → ℝ) (j : J) : D (core v,core v) j = v j.2.2.2 := by
  rcases j with ⟨u,w,b,j⟩
  cases u <;> cases w <;> cases b <;> simp [D,pairEmbed,diamondEmbed,core,pt]



theorem strict_cube (s : ℝ) : MeanGraph.StrictCube (adjust s) := by
  intro w hw
  let v := (50000/50001:ℝ) • w
  have hv : ‖v‖ < 1 := by
    have hw' : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      (by simpa only [Real.norm_eq_abs] using hw)
    unfold v
    rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 50000/50001)]
    linarith
  refine ⟨(core v,core (-v)),?_,?_⟩
  · rw [Prod.norm_def,core_norm,core_norm,norm_neg,max_self]
    exact hv
  intro i
  simp only [adjust_apply,q_core,weight_core,Pi.neg_apply,v,Pi.smul_apply,smul_eq_mul]
  ring

abbrev U := (volume : Measure unitInterval)
abbrev Example (s : ℝ) := MeanGraph U D (adjust s)

theorem preserves_constants (s : ℝ) : MeanGraph.Unital U D (adjust s) := by
  apply MeanGraph.unital _ _ _ (core 1,core 1)
  · rw [Prod.norm_def,max_self,core_norm]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => by simp)
  · intro j
    exact D_core 1 j
  intro i
  simp [adjust_apply,q_core,weight_core]

theorem interpolates (s : ℝ) : MeanGraph.StrictData U D (adjust s) :=
  MeanGraph.strict U D _ (strict_cube s)

theorem index_lower (s : ℝ) : 9/20 ≤ index (Example s) :=
  MeanGraph.lower U D _ (strict_cube s)

theorem adjust_error (y : Y × Y) (hy : ‖y‖ ≤ 1) (i : Fin 5) :
    |adjust 1 i y - q i y.1| ≤ 1/50000 := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (show max ‖y.1‖ ‖y.2‖ ≤ 1 from hy)
  rw [adjust_one,add_sub_cancel_left,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/100000)]
  linarith [weight_le i y.1,weight_le i y.2,abs_sub (weight i y.1) (weight i y.2)]

def doubleShift : Y × Y →L[ℝ] Y × Y :=
  (shift.prod shift).comp (ContinuousLinearMap.fst ℝ Y Y)

theorem index_upper : index (Example 1) ≤ 28/59 := by
  apply MeanGraph.upper U D (adjust 1) doubleShift (by norm_num) (by norm_num)
  · intro y hy
    change max ‖shift y.1‖ ‖shift y.1‖ ≤ _
    rw [max_self]
    exact shift_base ((_root_.norm_fst_le y).trans hy)
  · intro y hy i
    change |adjust 1 i (shift y.1,shift y.1)| ≤ _
    rw [adjust_diag]
    exact shift_image ((_root_.norm_fst_le y).trans hy) i
  · intro i y hy hq he
    change |adjust 1 i (shift y.1,shift y.1)| ≤ _
    rw [adjust_diag]
    apply robust_active _ _ ((_root_.norm_fst_le y).trans hy)
    · intro j
      have hj := abs_le.mp (hq j)
      have hk := abs_le.mp (adjust_error y hy j)
      rw [abs_le]
      constructor <;> linarith
    have h := abs_sub (adjust 1 i y - q i y.1) (-(q i y.1))
    rw [abs_neg,sub_neg_eq_add,sub_add_cancel,he] at h
    linarith [adjust_error y hy i]
  obtain ⟨y,hy,hq,j,hj⟩ := norm_one_witness
  refine ⟨(y,y),by rw [Prod.norm_def,max_self]; exact hy,?_,j,?_⟩
  · intro i
    rw [adjust_diag]
    exact hq i
  change |adjust 1 j (shift y,shift y)| = 1
  rw [adjust_diag]
  exact hj

theorem mean_counterexample :
    Nonempty (CompleteSpace (Example 1)) ∧
    MeanGraph.Unital U D (adjust 1) ∧ MeanGraph.StrictData U D (adjust 1) ∧
    9/20 ≤ index (Example 1) ∧ index (Example 1) ≤ 28/59 :=
  ⟨⟨inferInstance⟩,preserves_constants _,interpolates _,index_lower _,index_upper⟩

theorem index_zero : 50000/50001 ≤ index (Example 0) := by
  apply lower_index
  intro T hT
  have h : ‖T‖ ≤ (50001/50000) * radius T := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg (by norm_num) (radius_nonneg T))
    intro x hx
    let y := MeanGraph.L U D (adjust 0) (T x)
    have h₀ : ‖MeanGraph.R U D (adjust 0) (T x)‖ ≤ radius T := by
      have hbase := MeanGraph.base U D (adjust 0) T
      have h₁ := ((MeanGraph.R U D (adjust 0)).comp T).le_opNorm x
      rw [hx,mul_one] at h₁
      exact h₁.trans hbase
    have hy : ‖y‖ ≤ radius T := (MeanGraph.norm_L_le U D (adjust 0) _).trans h₀
    apply (MeanGraph.norming U D (adjust 0) _ _).mpr
    constructor
    · linarith [radius_nonneg T]
    intro i
    change |adjust 0 i y| ≤ _
    have h₁ := abs_le.mp ((weight_le i y.1).trans ((_root_.norm_fst_le y).trans hy))
    have h₂ := abs_le.mp ((weight_le i y.2).trans ((_root_.norm_snd_le y).trans hy))
    rw [adjust_apply,abs_le]
    constructor <;> linarith
  linarith

#print axioms index_zero
#print axioms D_core
#print axioms preserves_constants
#print axioms interpolates
#print axioms index_lower
#print axioms index_upper
#print axioms mean_counterexample
end Five
end Winter.Numerical
