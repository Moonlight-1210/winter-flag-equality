import NumericalTilt
import NumericalEllipse

/-! A uniform 9/20 lower bound for simultaneous constraints, independent
of the number of coordinates or attainment of any of the suprema. -/
noncomputable section
namespace Winter.Numerical
variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : X →L[ℝ] Y} {q : I → StrongDual ℝ X}

theorem simultaneous_radius_improved (hn : Norming R q) (ha : CubeApprox q)
    {T : X →L[ℝ] X} (hT : ‖T‖ = 1) (hbase : ‖R.comp T‖ ≤ radius T) :
    9/20 ≤ radius T := by
  by_contra! ht
  exact tilt_contradiction hn ha hbase hT ht (fun j _ hx => ellipse hn ha hT hbase ht j hx)

theorem simultaneous_index_improved [Nontrivial X] (hn : Norming R q) (ha : CubeApprox q)
    (hbase : ∀ T : X →L[ℝ] X, ‖R.comp T‖ ≤ radius T) :
    9/20 ≤ index X :=
  lower_index (fun T hT => simultaneous_radius_improved hn ha hT (hbase T))

#print axioms simultaneous_radius_improved
#print axioms simultaneous_index_improved
end Winter.Numerical
