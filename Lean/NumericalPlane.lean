import NumericalDiamond
import Mathlib.Tactic.FinCases

/-! A five-dimensional block, three functionals and a scaled rotation.
All coefficients and all supporting inequalities are rational. -/
noncomputable section
open WithLp Set
namespace Winter.Numerical.Plane

abbrev Y := Diamond (Diamond (Fin 3 → ℝ))

def pt (a b : ℝ) (w : Fin 3 → ℝ) : Y := toLp 1 (a,toLp 1 (b,w))

theorem norm_pt (a b : ℝ) (w : Fin 3 → ℝ) :
    ‖pt a b w‖ = |a| + |b| + ‖w‖ := by
  simp only [pt,prod_norm_eq_of_L1,toLp_fst,toLp_snd,Real.norm_eq_abs,add_assoc]

def q (i : Fin 3) : StrongDual ℝ Y :=
  { toFun := fun x =>
      (if i = 0 then (0:ℝ) else if i = 1 then 3/4 else -3/4) * x.fst +
      (if i = 0 then (25/12:ℝ) else 79/48) * x.snd.fst + x.snd.snd i
    map_add' := by intro x y; simp only [add_fst,add_snd,Pi.add_apply]; ring
    map_smul' := by intro x y; simp only [smul_fst,smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring
    cont := by fun_prop }

theorem q0 (a b : ℝ) (w : Fin 3 → ℝ) :
    q 0 (pt a b w) = 25/12 * b + w 0 := by
  change (0:ℝ) * a + 25/12 * b + w 0 = _
  ring

theorem q1 (a b : ℝ) (w : Fin 3 → ℝ) :
    q 1 (pt a b w) = 3/4 * a + 79/48 * b + w 1 := rfl

theorem q2 (a b : ℝ) (w : Fin 3 → ℝ) :
    q 2 (pt a b w) = -3/4 * a + 79/48 * b + w 2 := rfl

def rot : Y →L[ℝ] Y :=
  { toFun := fun x => pt (-12/25 * x.snd.fst) (12/25 * x.fst) 0
    map_add' := by
      intro x y
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [pt]; ring
      apply WithLp.ofLp_injective
      simp [pt,mul_add]
    map_smul' := by
      intro r x
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [pt]; ring
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [pt]; ring
      simp [pt]
    cont := by unfold pt; fun_prop }

theorem rot_pt (a b : ℝ) (w : Fin 3 → ℝ) :
    rot (pt a b w) = pt (-12/25 * b) (12/25 * a) 0 := rfl

theorem cube_image (w : Fin 3 → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    ∃ x : Y, ‖x‖ ≤ 1 ∧ ∀ i, q i x = w i := by
  refine ⟨pt 0 0 w,?_,?_⟩
  · rw [norm_pt,abs_zero,zero_add,zero_add]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by simpa [Real.norm_eq_abs])
  intro i
  fin_cases i <;> simp [q0,q1,q2]

theorem rot_base {x : Y} (hx : ‖x‖ ≤ 1) : ‖rot x‖ ≤ 12/25 := by
  have h (a b : ℝ) (w : Fin 3 → ℝ) (hw : ‖pt a b w‖ ≤ 1) :
      ‖rot (pt a b w)‖ ≤ 12/25 := by
    rw [norm_pt] at hw
    rw [rot_pt,norm_pt,norm_zero,abs_mul,abs_mul]
    norm_num
    linarith [norm_nonneg w]
  exact h x.fst x.snd.fst x.snd.snd hx

theorem rot_image {x : Y} (hx : ‖x‖ ≤ 1) (i : Fin 3) : |q i (rot x)| ≤ 1 := by
  let a := x.fst
  let b := x.snd.fst
  let w := x.snd.snd
  change ‖pt a b w‖ ≤ 1 at hx
  rw [norm_pt] at hx
  change |q i (rot (pt a b w))| ≤ 1
  have ha := abs_le.mp (le_refl |a|)
  have hb := abs_le.mp (le_refl |b|)
  rw [rot_pt,abs_le]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    simp only [q0,q1,q2,Pi.zero_apply] <;>
    constructor <;> linarith [norm_nonneg w]

theorem active (i : Fin 3) (x : Y) (hx : ‖x‖ ≤ 1) (hq : ∀ j, |q j x| ≤ 1)
    (he : |q i x| = 1) : |q i (rot x)| ≤ 12/25 := by
  let a := x.fst
  let b := x.snd.fst
  let w := x.snd.snd
  change ‖pt a b w‖ ≤ 1 at hx
  change ∀ j, |q j (pt a b w)| ≤ 1 at hq
  change |q i (pt a b w)| = 1 at he
  change |q i (rot (pt a b w))| ≤ 12/25
  rw [norm_pt] at hx
  have ha := abs_le.mp (le_refl |a|)
  have hb := abs_le.mp (le_refl |b|)
  have hc (j) : -‖w‖ ≤ w j ∧ w j ≤ ‖w‖ :=
    abs_le.mp (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w j)
  have hp := abs_le.mp (hq 1)
  have hn := abs_le.mp (hq 2)
  rw [q1] at hp
  rw [q2] at hn
  obtain ⟨c₀,d₀⟩ := hc 0
  obtain ⟨c₁,d₁⟩ := hc 1
  obtain ⟨c₂,d₂⟩ := hc 2
  rw [rot_pt,abs_le]
  rw [abs_eq zero_le_one] at he
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    simp only [q0,q1,q2,Pi.zero_apply] at he ⊢ <;>
    rcases he with he | he <;> constructor <;> linarith [norm_nonneg w]

#print axioms cube_image
#print axioms rot_base
#print axioms rot_image
#print axioms active
end Winter.Numerical.Plane
