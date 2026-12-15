import NumericalSeparation
import NumericalFamilyLine


/-! Two directions with different costs at the last parameter. -/
noncomputable section
open Set
namespace Winter.Numerical.Five.Family.Gap
set_option backward.isDefEq.respectTransparency false

def cost (b : Bool) : ℝ := if b then 1 else 223/200

variable {A : ℝ}

def ray (A : ℝ) (b : Bool) (i : Fin 5) : ℝ :=
  if i = 0 then A+(if b then 0 else 23/200) else
  if i = 1 ∨ i = 2 then 173/100+(if b then 0 else -23/200) else if b then 0 else -23/200

theorem ray_bound (hA : Range A) (p : Fin 5 → ℝ) (hp : ∀ i, |p i| < 1) (t) (ht : 0 ≤ t) (b : Bool)
    (h0 : p 0 + t*(A+(if b then 0 else 23/200)) ≤ 1+cost b*t)
    (h1 : max (p 1) (p 2) + t*(173/100+(if b then 0 else -23/200)) ≤ 1+cost b*t) :
    ∀ i, |p i+t*ray A b i| ≤ 1+cost b*t := by
  intro i
  have hA₀ := mul_nonneg hA.valid.pos.le ht
  have hx := abs_lt.mp (hp i)
  have hx₁ := le_max_left (p 1) (p 2)
  have hx₂ := le_max_right (p 1) (p 2)
  rw [abs_le]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    cases b <;> norm_num [cost,ray,Fin.ext_iff] at h0 h1 ⊢ <;> constructor <;> linarith

/-- One of the two rays reaches a tested observation early enough
to force a strict upper bound for the first slope. -/
theorem two_rays (hA : Range A) (p : Fin 5 → ℝ) (hp : ∀ i, |p i| < 1) (F G H : ℝ)
    (hf : 9999/10000 < F) (hgh : G-H ≤ 7/125)
    (hg : ∀ t : ℝ, 0 ≤ t → (∀ i, |p i+t*ray A false i| ≤ 1+223/200*t) →
      p 0+t*ray A false 0 = 1+223/200*t → F+t*G ≤ 4863/10000*(1+223/200*t))
    (hh : ∀ t : ℝ, 0 ≤ t → (∀ i, |p i+t*ray A true i| ≤ 1+1*t) →
      ∀ i, near i → p i+t*ray A true i = 1+1*t → F+t*H ≤ 29/50*(1+1*t)) :
    G < -(1084449/2000000)*p 0 := by
  have ha : 0 < A - 1 := by linarith [hA.1]
  let t₀ := (1-p 0)/(A-1)
  have h0 : 0 ≤ t₀ := div_nonneg (by linarith [abs_lt.mp (hp 0)]) ha.le
  have ht₀ : t₀*(A-1) = 1-p 0 := div_mul_cancel₀ _ ha.ne'
  have he : p 0+t₀*(A+23/200) = 1+223/200*t₀ := by linarith
  have hu₀ : t₀*(10564/10000) ≤ 1-p 0 := by linarith [mul_le_mul_of_nonneg_left hA.1 h0]
  let P := max (p 1) (p 2)
  by_contra! h
  by_cases hP : P+t₀*(173/100 + -23/200) ≤ 1+223/200*t₀
  · have hfg := hg t₀ h0 (ray_bound hA p hp t₀ h0 false he.le (by exact hP)) he
    have h' := mul_le_mul_of_nonneg_left h h0
    have hh₀ := mul_le_mul_of_nonneg_right hu₀ (by linarith [abs_lt.mp (hp 0)] : 0 ≤ 1+p 0)
    linarith [sq_nonneg (p 0),abs_lt.mp (hp 0)]
  let t := (1-P)*(100/73)
  have ht : 0 ≤ t := by
    have hp' : P < 1 := max_lt (abs_lt.mp (hp 1)).2 (abs_lt.mp (hp 2)).2
    unfold t
    linarith
  have hu : t ≤ 649/1000*(1-p 0) := by

    unfold t
    linarith [abs_lt.mp (hp 0)]
  have hq₀ : p 0+t*(A+0) ≤ 1+1*t := by linarith [abs_lt.mp (hp 0),mul_le_mul_of_nonneg_left hA.2 ht]
  have hq₁ : P+t*(173/100+0) = 1+1*t := by unfold t; ring
  have hq := hh t ht (ray_bound hA p hp t ht true hq₀ hq₁.le)
  have hfh : F+t*H ≤ 29/50*(1+1*t) := by
    rcases max_choice (p 1) (p 2) with he|he
    · apply hq 1 (Or.inl rfl)
      change p 1+t*(173/100+0) = _
      rw [← he]
      exact hq₁
    apply hq 2 (Or.inr rfl)
    change p 2+t*(173/100+0) = _
    rw [← he]
    exact hq₁
  have hk : 0 ≤ 159/250+(1084449/2000000)*p 0 := by linarith [abs_lt.mp (hp 0)]
  have hm := mul_le_mul_of_nonneg_right hu hk
  have h' : -(1084449/2000000)*p 0 - 7/125 ≤ H := by linarith
  linarith [mul_le_mul_of_nonneg_left h' ht,sq_nonneg (p 0 + 187551/2168898)]

section Abstract
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : E →L[ℝ] F} {Q : Fin 5 → StrongDual ℝ E}

private theorem ray_test (hn : Norming R Q) (f : StrongDual ℝ E) (g : Bool → E)
    (hg : ∀ b, ‖R (g b)‖ ≤ cost b) (hq : ∀ b i, Q i (g b) = ray A b i)
    (x : E) (hx : ‖x‖ < 1) (b : Bool) (i : Fin 5) (c : ℝ)
    (h : ∀ z, ‖z‖ ≤ 1 → |Q i z| = 1 → |f z| ≤ c)
    (t : ℝ) (ht : 0 ≤ t) (hv : ∀ j, |Q j x+t*ray A b j| ≤ 1+cost b*t)
    (he : Q i x+t*ray A b i = 1+cost b*t) : f x+t*f (g b) ≤ c*(1+cost b*t) := by
  have hnx := (hn x _).mp le_rfl
  have hm : 0 < 1 + cost b*t := by cases b <;> norm_num [cost] <;> linarith
  let z := x + t • g b
  have hz : ‖z‖ ≤ 1+cost b*t := by
    apply (hn _ _).mpr
    constructor
    · unfold z
      rw [map_add,map_smul]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,mul_comm (cost b)]
      exact add_le_add (hnx.1.trans hx.le) (mul_le_mul_of_nonneg_left (hg b) ht)
    intro j
    unfold z
    rw [map_add,map_smul,smul_eq_mul,hq]
    exact hv j
  have hb : ‖(1+cost b*t)⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm),inv_mul_le_iff₀ hm,mul_one]
    exact hz
  have he' : |Q i ((1+cost b*t)⁻¹ • z)| = 1 := by
    unfold z
    rw [map_smul,smul_eq_mul,map_add,map_smul,smul_eq_mul,hq,he,inv_mul_cancel₀ hm.ne',abs_one]
  have hh := h _ hb he'
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hm),inv_mul_le_iff₀ hm,mul_comm] at hh
  have h := (le_abs_self _).trans hh
  unfold z at h
  rwa [map_add,map_smul,smul_eq_mul] at h

/-- Uniform control on two types of active faces is inconsistent with
a near-norming input. -/
theorem ray_slope (hA : Range A) (hn : Norming R Q) (f : StrongDual ℝ E) (g : Bool → E)
    (hg : ∀ b, ‖R (g b)‖ ≤ cost b) (hq : ∀ b i, Q i (g b) = ray A b i)
    (hd : |f (g false)-f (g true)| ≤ 7/125)
    (h0 : ∀ z, ‖z‖ ≤ 1 → |Q 0 z| = 1 → |f z| ≤ 4863/10000)
    (h1 : ∀ i, near i → ∀ z, ‖z‖ ≤ 1 → |Q i z| = 1 → |f z| ≤ 29/50)
    (x : E) (hx : ‖x‖ < 1) (hfx : 9999/10000 < f x) :
    f (g false) < -(1084449/2000000) * Q 0 x := by
  have hnx := (hn x _).mp le_rfl
  have hp (i) := (hnx.2 i).trans_lt hx
  apply two_rays hA (fun i => Q i x) hp (f x) (f (g false)) (f (g true)) hfx
    ((le_abs_self _).trans hd)
  · exact ray_test hn f g hg hq x hx false 0 _ h0
  intro t ht hv i hi he
  exact ray_test hn f g hg hq x hx true i _ (h1 i hi) t ht hv he

theorem ray_conflict (hA : Range A) (hn : Norming R Q) (f : StrongDual ℝ E) (g : Bool → E)
    (hg : ∀ b, ‖R (g b)‖ ≤ cost b) (hq : ∀ b i, Q i (g b) = ray A b i)
    (hd : |f (g false)-f (g true)| ≤ 7/125)
    (h0 : ∀ z, ‖z‖ ≤ 1 → |Q 0 z| = 1 → |f z| ≤ 4863/10000)
    (h1 : ∀ i, near i → ∀ z, ‖z‖ ≤ 1 → |Q i z| = 1 → |f z| ≤ 29/50)
    (x : E) (hx : ‖x‖ < 1) (hfx : 9999/10000 < |f x|) : False := by
  have aux (z : E) (hz : ‖z‖ < 1) (hf : 9999/10000 < f z) : False := by
    have h := ray_slope hA hn f g hg hq hd h0 h1 z hz hf
    have hd' : |-f (g false) - -f (g true)| ≤ 7/125 := by
      rw [neg_sub_neg,abs_sub_comm]
      exact hd
    have h' := ray_slope hA hn (-f) g hg hq hd'
      (fun w hw he => by change |-f w| ≤ _; rw [abs_neg]; exact h0 w hw he)
      (fun i hi w hw he => by change |-f w| ≤ _; rw [abs_neg]; exact h1 i hi w hw he)
      (-z) (by rwa [norm_neg]) (by change _ < -f (-z); rwa [map_neg,neg_neg])
    change -f (g false) < -(1084449/2000000)*Q 0 (-z) at h'
    rw [map_neg] at h'
    linarith
  rcases lt_abs.mp hfx with h|h
  · exact aux x hx h
  exact aux (-x) (by rwa [norm_neg]) (by rw [map_neg]; linarith)

end Abstract
#print axioms two_rays
#print axioms ray_conflict
end Winter.Numerical.Five.Family.Gap
