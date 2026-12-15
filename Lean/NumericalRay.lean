import NumericalExactFive

/-! Two tests on rays with a common base bound. The same finite
inequality can be used both in the sequence and the mean model. -/
noncomputable section
open Set
namespace Winter.Numerical.Five
set_option backward.isDefEq.respectTransparency false

def ray (b : Bool) (i : Fin 5) : ℝ :=
  if i = 0 then 59/28 + 1/5 else
  if i = 1 ∨ i = 2 then 58/33 + (if b then 1/5 else -1/5) else 15/11 - 1/5

def near (i : Fin 5) : Prop := i = 1 ∨ i = 2

theorem ray_bound (p : Fin 5 → ℝ) (hp : ∀ i, |p i| < 1) (t) (ht : 0 ≤ t) (b : Bool)
    (h0 : p 0 + t*(59/28+1/5) ≤ 1+6/5*t)
    (h1 : max (p 1) (p 2) + t*(58/33+(if b then 1/5 else -1/5)) ≤ 1+6/5*t) :
    ∀ i, |p i+t*ray b i| ≤ 1+6/5*t := by
  intro i
  have hx := abs_lt.mp (hp i)
  rw [abs_le]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
  · change -(1+6/5*t) ≤ p 0+t*(59/28+1/5) ∧ p 0+t*(59/28+1/5) ≤ _
    exact ⟨by linarith,h0⟩
  · rw [show ray b 1 = 58/33+(if b then 1/5 else -1/5) from rfl]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at h1 ⊢ <;>
      constructor <;> linarith [le_max_left (p 1) (p 2)]
  · rw [show ray b 2 = 58/33+(if b then 1/5 else -1/5) from rfl]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at h1 ⊢ <;>
      constructor <;> linarith [le_max_right (p 1) (p 2)]
  · rw [show ray b 3 = 15/11-1/5 from rfl]
    constructor <;> linarith
  rw [show ray b 4 = 15/11-1/5 from rfl]
  constructor <;> linarith

/-- One of the two rays reaches a tested observation early enough
to force a strict upper bound for the first slope. -/
theorem two_rays (p : Fin 5 → ℝ) (hp : ∀ i, |p i| < 1) (F G H : ℝ)
    (hf : 999/1000 < F) (hgh : G-H ≤ 24/125)
    (hg : ∀ t : ℝ, 0 ≤ t → (∀ i, |p i+t*ray false i| ≤ 1+6/5*t) →
      p 0+t*ray false 0 = 1+6/5*t → F+t*G ≤ 239/500*(1+6/5*t))
    (hh : ∀ t : ℝ, 0 ≤ t → (∀ i, |p i+t*ray true i| ≤ 1+6/5*t) →
      ∀ i, near i → p i+t*ray true i = 1+6/5*t → F+t*H ≤ 59/100*(1+6/5*t)) :
    G < -(23/40)*p 0 := by
  let t₀ := (1-p 0)*(28/31)
  have h0 : 0 ≤ t₀ := by unfold t₀; linarith [abs_lt.mp (hp 0)]
  have he : p 0+t₀*(59/28+1/5) = 1+6/5*t₀ := by unfold t₀; ring
  let P := max (p 1) (p 2)
  by_contra! h
  by_cases hP : P+t₀*(58/33-1/5) ≤ 1+6/5*t₀
  · have hfg := hg t₀ h0 (ray_bound p hp t₀ h0 false he.le (by simp only [Bool.false_eq_true,if_false]; unfold P at hP; linarith)) he
    have h' := mul_le_mul_of_nonneg_left h h0
    unfold t₀ at h' hfg
    linarith [sq_nonneg (p 0),abs_lt.mp (hp 0)]
  let t := (1-P)*(33/25)
  have ht : 0 ≤ t := by
    have hp' : P < 1 := max_lt (abs_lt.mp (hp 1)).2 (abs_lt.mp (hp 2)).2
    unfold t
    linarith
  have hu : t ≤ 43/100*(1-p 0) := by
    unfold t₀ at hP
    unfold t
    linarith [abs_lt.mp (hp 0)]
  have hq₀ : p 0+t*(59/28+1/5) ≤ 1+6/5*t := by linarith [abs_lt.mp (hp 0)]
  have hq₁ : P+t*(58/33+1/5) = 1+6/5*t := by unfold t; ring
  have hq := hh t ht (ray_bound p hp t ht true hq₀ hq₁.le)
  have hfh : F+t*H ≤ 59/100*(1+6/5*t) := by
    rcases max_choice (p 1) (p 2) with he|he
    · apply hq 1 (Or.inl rfl)
      change p 1+t*(58/33+1/5) = _
      rw [← he]
      exact hq₁
    apply hq 2 (Or.inr rfl)
    change p 2+t*(58/33+1/5) = _
    rw [← he]
    exact hq₁
  have hk : 0 ≤ 9/10+(23/40)*p 0 := by linarith [abs_lt.mp (hp 0)]
  have hm := mul_le_mul_of_nonneg_right hu hk
  have h' : -(23/40)*p 0 - 24/125 ≤ H := by linarith
  linarith [mul_le_mul_of_nonneg_left h' ht,sq_nonneg (p 0 + 13/46)]

section Abstract
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : E →L[ℝ] F} {Q : Fin 5 → StrongDual ℝ E}

private theorem ray_test (hn : Norming R Q) (f : StrongDual ℝ E) (g : Bool → E)
    (hg : ∀ b, ‖R (g b)‖ ≤ 6/5) (hq : ∀ b i, Q i (g b) = ray b i)
    (x : E) (hx : ‖x‖ < 1) (b : Bool) (i : Fin 5) (c : ℝ)
    (h : ∀ z, ‖z‖ ≤ 1 → |Q i z| = 1 → |f z| ≤ c)
    (t : ℝ) (ht : 0 ≤ t) (hv : ∀ j, |Q j x+t*ray b j| ≤ 1+6/5*t)
    (he : Q i x+t*ray b i = 1+6/5*t) : f x+t*f (g b) ≤ c*(1+6/5*t) := by
  have hnx := (hn x _).mp le_rfl
  have hm : 0 < 1 + 6/5*t := by positivity
  let z := x + t • g b
  have hz : ‖z‖ ≤ 1+6/5*t := by
    apply (hn _ _).mpr
    constructor
    · unfold z
      rw [map_add,map_smul]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,mul_comm (6/5:ℝ)]
      exact add_le_add (hnx.1.trans hx.le) (mul_le_mul_of_nonneg_left (hg b) ht)
    intro j
    unfold z
    rw [map_add,map_smul,smul_eq_mul,hq]
    exact hv j
  have hb : ‖(1+6/5*t)⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm),inv_mul_le_iff₀ hm,mul_one]
    exact hz
  have he' : |Q i ((1+6/5*t)⁻¹ • z)| = 1 := by
    unfold z
    rw [map_smul,smul_eq_mul,map_add,map_smul,smul_eq_mul,hq,he,inv_mul_cancel₀ hm.ne',abs_one]
  have hh := h _ hb he'
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hm),inv_mul_le_iff₀ hm,mul_comm] at hh
  have h := (le_abs_self _).trans hh
  unfold z at h
  rwa [map_add,map_smul,smul_eq_mul] at h

/-- Uniform control on two types of active faces is inconsistent with
a near-norming input. -/
theorem ray_slope (hn : Norming R Q) (f : StrongDual ℝ E) (g : Bool → E)
    (hg : ∀ b, ‖R (g b)‖ ≤ 6/5) (hq : ∀ b i, Q i (g b) = ray b i)
    (hd : |f (g false)-f (g true)| ≤ 24/125)
    (h0 : ∀ z, ‖z‖ ≤ 1 → |Q 0 z| = 1 → |f z| ≤ 239/500)
    (h1 : ∀ i, near i → ∀ z, ‖z‖ ≤ 1 → |Q i z| = 1 → |f z| ≤ 59/100)
    (x : E) (hx : ‖x‖ < 1) (hfx : 999/1000 < f x) :
    f (g false) < -(23/40) * Q 0 x := by
  have hnx := (hn x _).mp le_rfl
  have hp (i) := (hnx.2 i).trans_lt hx
  apply two_rays (fun i => Q i x) hp (f x) (f (g false)) (f (g true)) hfx
    ((le_abs_self _).trans hd)
  · exact ray_test hn f g hg hq x hx false 0 _ h0
  intro t ht hv i hi he
  exact ray_test hn f g hg hq x hx true i _ (h1 i hi) t ht hv he

theorem ray_conflict (hn : Norming R Q) (f : StrongDual ℝ E) (g : Bool → E)
    (hg : ∀ b, ‖R (g b)‖ ≤ 6/5) (hq : ∀ b i, Q i (g b) = ray b i)
    (hd : |f (g false)-f (g true)| ≤ 24/125)
    (h0 : ∀ z, ‖z‖ ≤ 1 → |Q 0 z| = 1 → |f z| ≤ 239/500)
    (h1 : ∀ i, near i → ∀ z, ‖z‖ ≤ 1 → |Q i z| = 1 → |f z| ≤ 59/100)
    (x : E) (hx : ‖x‖ < 1) (hfx : 999/1000 < |f x|) : False := by
  have aux (z : E) (hz : ‖z‖ < 1) (hf : 999/1000 < f z) : False := by
    have h := ray_slope hn f g hg hq hd h0 h1 z hz hf
    have hd' : |-f (g false) - -f (g true)| ≤ 24/125 := by
      rw [neg_sub_neg,abs_sub_comm]
      exact hd
    have h' := ray_slope hn (-f) g hg hq hd'
      (fun w hw he => by change |-f w| ≤ _; rw [abs_neg]; exact h0 w hw he)
      (fun i hi w hw he => by change |-f w| ≤ _; rw [abs_neg]; exact h1 i hi w hw he)
      (-z) (by rwa [norm_neg]) (by change _ < -f (-z); rwa [map_neg,neg_neg])
    change -f (g false) < -(23/40)*Q 0 (-z) at h'
    rw [map_neg] at h'
    linarith
  rcases lt_abs.mp hfx with h|h
  · exact aux x hx h
  exact aux (-x) (by rwa [norm_neg]) (by rw [map_neg]; linarith)

end Abstract
#print axioms two_rays
#print axioms ray_conflict
end Winter.Numerical.Five
