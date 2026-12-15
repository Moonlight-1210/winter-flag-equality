import NumericalShift
noncomputable section
namespace Winter.Numerical.Shift
open Plane
theorem robust_active (i : Fin 3) (x : Y) (hx : ‖x‖ ≤ 1) (hq : ∀ j, |q j x| ≤ 1 + 1/5000)
    (he : 1 - 1/5000 ≤ |q i x|) : |q i (shift x)| ≤ 10/21 := by
  let a := x.fst
  let b := x.snd.fst
  let w := x.snd.snd
  change ‖pt a b w‖ ≤ 1 at hx
  change ∀ j, |q j (pt a b w)| ≤ 1 + 1/5000 at hq
  change 1 - 1/5000 ≤ |q i (pt a b w)| at he
  change |q i (shift (pt a b w))| ≤ 10/21
  rw [norm_pt] at hx
  have ha := abs_le.mp (le_refl |a|)
  have hb := abs_le.mp (le_refl |b|)
  have hc (j) : -‖w‖ ≤ w j ∧ w j ≤ ‖w‖ :=
    abs_le.mp (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w j)
  have hz := abs_le.mp (hq 0)
  rw [q0] at hz
  have hp := abs_le.mp (hq 1)
  have hn := abs_le.mp (hq 2)
  rw [q1] at hp
  rw [q2] at hn
  obtain ⟨c₀,d₀⟩ := hc 0
  obtain ⟨c₁,d₁⟩ := hc 1
  obtain ⟨c₂,d₂⟩ := hc 2
  rw [shift_pt,abs_le]
  rw [le_abs] at he
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    simp only [q0,q1,q2,Pi.smul_apply,smul_eq_mul,signs0,signs1,signs2] at he ⊢ <;>
    rcases he with he | he <;> constructor <;> linarith [norm_nonneg w]


#print axioms robust_active
end Winter.Numerical.Shift
