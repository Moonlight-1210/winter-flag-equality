import NumericalPlane

/-! An alternative rank-two operator with a smaller ratio.  The image of
the second scalar coordinate is moved into the cube summand. -/
noncomputable section
open WithLp Set
namespace Winter.Numerical.Shift
open Plane
def q (i : Fin 3) : StrongDual ℝ Y :=
  { toFun := fun x =>
      (if i = 0 then (0:ℝ) else if i = 1 then 5/7 else -5/7) * x.fst +
      (if i = 0 then (21/10:ℝ) else 7/4) * x.snd.fst + x.snd.snd i
    map_add' := by intro x y; simp only [add_fst,add_snd,Pi.add_apply]; ring
    map_smul' := by intro x y; simp only [smul_fst,smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring
    cont := by fun_prop }

theorem q0 (a b : ℝ) (w : Fin 3 → ℝ) :
    q 0 (pt a b w) = 21/10 * b + w 0 := by
  change (0:ℝ) * a + 21/10 * b + w 0 = _
  ring

theorem q1 (a b : ℝ) (w : Fin 3 → ℝ) :
    q 1 (pt a b w) = 5/7 * a + 7/4 * b + w 1 := rfl

theorem q2 (a b : ℝ) (w : Fin 3 → ℝ) :
    q 2 (pt a b w) = -5/7 * a + 7/4 * b + w 2 := rfl

def signs (i : Fin 3) : ℝ := if i = 0 then 0 else if i = 1 then -1 else 1

theorem signs0 : signs 0 = 0 := rfl
theorem signs1 : signs 1 = -1 := rfl
theorem signs2 : signs 2 = 1 := rfl

theorem norm_signs : ‖signs‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    unfold signs
    split_ifs <;> norm_num
  simpa [signs] using norm_le_pi_norm signs 1

def shift : Y →L[ℝ] Y :=
  { toFun := fun x => pt 0 (10/21 * x.fst) ((10/21 * x.snd.fst) • signs)
    map_add' := by
      intro x y
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [pt]
      apply WithLp.ofLp_injective
      simp [pt,mul_add,add_smul]
    map_smul' := by
      intro r x
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [pt]
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [pt]; ring
      simp [pt,smul_smul,mul_left_comm]
    cont := by unfold pt; fun_prop }

theorem shift_pt (a b : ℝ) (w : Fin 3 → ℝ) :
    shift (pt a b w) = pt 0 (10/21 * a) ((10/21 * b) • signs) := rfl
theorem cube_image (w : Fin 3 → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    ∃ x : Y, ‖x‖ ≤ 1 ∧ ∀ i, q i x = w i := by
  refine ⟨pt 0 0 w,?_,?_⟩
  · rw [norm_pt,abs_zero,zero_add,zero_add]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by simpa [Real.norm_eq_abs])
  intro i
  fin_cases i <;> simp [q0,q1,q2]

theorem rot_base {x : Y} (hx : ‖x‖ ≤ 1) : ‖shift x‖ ≤ 10/21 := by
  have h (a b : ℝ) (w : Fin 3 → ℝ) (hw : ‖pt a b w‖ ≤ 1) :
      ‖shift (pt a b w)‖ ≤ 10/21 := by
    rw [norm_pt] at hw
    rw [shift_pt,norm_pt,abs_zero,zero_add,abs_mul,norm_smul,Real.norm_eq_abs,abs_mul,norm_signs]
    norm_num
    linarith [norm_nonneg w]
  exact h x.fst x.snd.fst x.snd.snd hx

theorem rot_image {x : Y} (hx : ‖x‖ ≤ 1) (i : Fin 3) : |q i (shift x)| ≤ 1 := by
  let a := x.fst
  let b := x.snd.fst
  let w := x.snd.snd
  change ‖pt a b w‖ ≤ 1 at hx
  rw [norm_pt] at hx
  change |q i (shift (pt a b w))| ≤ 1
  have ha := abs_le.mp (le_refl |a|)
  have hb := abs_le.mp (le_refl |b|)
  rw [shift_pt,abs_le]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    simp only [q0,q1,q2,Pi.smul_apply,smul_eq_mul,signs0,signs1,signs2] <;>
    constructor <;> linarith [norm_nonneg w]

theorem active (i : Fin 3) (x : Y) (hx : ‖x‖ ≤ 1) (hq : ∀ j, |q j x| ≤ 1)
    (he : |q i x| = 1) : |q i (shift x)| ≤ 10/21 := by
  let a := x.fst
  let b := x.snd.fst
  let w := x.snd.snd
  change ‖pt a b w‖ ≤ 1 at hx
  change ∀ j, |q j (pt a b w)| ≤ 1 at hq
  change |q i (pt a b w)| = 1 at he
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
  rw [abs_eq zero_le_one] at he
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    simp only [q0,q1,q2,Pi.smul_apply,smul_eq_mul,signs0,signs1,signs2] at he ⊢ <;>
    rcases he with he | he <;> constructor <;> linarith [norm_nonneg w]

#print axioms cube_image
#print axioms rot_base
#print axioms rot_image
#print axioms active

theorem norm_one_witness :
    ∃ y : Y, ‖y‖ ≤ 1 ∧ (∀ i, |q i y| ≤ 1) ∧ |q 0 (shift y)| = 1 := by
  refine ⟨pt 1 0 0,?_,?_,?_⟩
  · norm_num [norm_pt]
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      norm_num [q0,q1,q2]
  norm_num [shift_pt,q0,signs]

#print axioms norm_one_witness
end Winter.Numerical.Shift


