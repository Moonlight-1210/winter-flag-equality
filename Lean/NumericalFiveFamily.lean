import NumericalSquare

/-! A common family preserving two pure cube rows. -/
noncomputable section
open Set WithLp MeasureTheory
namespace Winter.Numerical.Five.Family
set_option backward.isDefEq.respectTransparency false

abbrev Rows := Fin 5 → StrongDual ℝ (Y × Y)

structure Good (q : Rows) : Prop where
  on_core : ∀ v w i, q i (core v,core w) = 100001/100000*v i - 1/100000*w i
  on_tail : ∀ i, i = 3 ∨ i = 4 → ∀ y, q i y =
    100001/100000 * weight i y.1 - 1/100000 * weight i y.2

abbrev Space (q : Rows) := MeanGraph U D q

theorem square_good (A : ℝ) : Good (Square.obs A) := by
  constructor
  · intro v w i
    change Square.slope i * 0 + Square.rate A i * 0 + 100001/100000*v i -
      1/100000*w i = _
    ring
  intro i hi y
  rw [Square.obs_apply]
  rcases hi with rfl|rfl <;> norm_num [Square.slope,Square.rate,Fin.ext_iff]

variable {q : Rows}
open MeanGraph

theorem amplifier (h : Good q) (v : Fin 5 → ℝ) (i : Fin 5) :
    q i (amplify v) = v i := by
  let w := (50000/50001:ℝ) • v
  change q i (core w,core (-w)) = _
  rw [h.on_core]
  simp only [w,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  ring

theorem cube (h : Good q) : StrictCube q := by
  intro w hw
  have hwn : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (by simpa only [Real.norm_eq_abs] using hw)
  refine ⟨amplify w,?_,amplifier h w⟩
  exact (amplify.le_opNorm _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hwn).trans_lt
    (amplify_bound.trans_lt (by norm_num)))

theorem unital (h : Good q) : Unital U D q := by
  apply MeanGraph.unital _ _ _ (core 1,core 1)
  · rw [Prod.norm_def,max_self,core_norm]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => by simp)
  · exact D_core 1
  intro i
  rw [h.on_core]
  norm_num

theorem strict (h : Good q) : StrictData U D q := MeanGraph.strict U D _ (cube h)

#print axioms square_good
#print axioms unital
#print axioms strict
end Winter.Numerical.Five.Family
