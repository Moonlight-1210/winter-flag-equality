import NumericalGrid

/-!
Elementary bounds for an oriented pair close to the extremal range.
Here a and b are the two output excesses above one.
-/
noncomputable section
namespace Winter.Numerical.Pair

variable {a b m n t : ℝ}

/-- Bound forced by the first signed chord, with the second argument
equal to the signed input of the principal row. -/
def floorB (a m n : ℝ) := 2*a^2/(1-m^2)-2 + a*((1-n)/(1+m))

theorem coarse {d : ℝ} (ha : 111684/100000 ≤ a)
    (hm : |m| ≤ 1) (hn : |n| ≤ 1) (hb : b ≤ 9/8)
    (hd : d = max 0 ((b-a*((1-|n|)/(1+|m|)))/2))
    (hc : a^2 ≤ (1+d)*(1-m^2)) :
    |m| ≤ 9/20 ∧ |m| < |n| ∧ 49/100 < b := by
  have hp : 0 ≤ a := by linarith
  have he : 0 ≤ a*((1-|n|)/(1+|m|)) :=
    mul_nonneg hp (div_nonneg (sub_nonneg.mpr hn) (by positivity))
  have hd' : d ≤ 9/16 := by rw [hd,max_le_iff]; constructor <;> linarith
  have hd₀ : 0 ≤ d := by rw [hd]; exact le_max_left _ _
  have hc' : a^2 ≤ 1+d := by nlinarith [mul_nonneg hd₀ (sq_nonneg m)]
  have ha₂ : 1247/1000 ≤ a^2 := by nlinarith
  have hd₁ : 0 < d := by linarith
  have hd₂ : d = (b-a*((1-|n|)/(1+|m|)))/2 := by
    rw [hd] at *
    exact max_eq_right (by exact (lt_of_not_ge (fun h => hd₁.ne (max_eq_left h).symm)).le)
  have hms : |m|^2 ≤ 1 := by nlinarith [abs_nonneg m]
  have hmp : 0 ≤ 1-m^2 := by rw [sq_abs] at hms; linarith
  refine ⟨?_,?_,by linarith⟩
  · have hw := mul_le_mul_of_nonneg_right hd' hmp
    rw [← sq_abs m] at hw hc
    nlinarith
  by_contra! h
  have h₁ : (111/100)*(1-|m|) ≤ a*(1-|n|) :=
    mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr hm) hp
  have hk : a*((1-|n|)/(1+|m|))*(1-m^2) = a*(1-|n|)*(1-|m|) := by
    rw [← sq_abs]
    field_simp
    ring
  have hh := congrArg (fun z : ℝ => z*(1-m^2)) hd₂
  have hw := mul_le_mul_of_nonneg_right hb hmp
  have he' := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hm)
  rw [← sq_abs m] at hw hc hh hk
  linarith only [ha₂,hc,hh,hk,hw,he',sq_nonneg (|m|-27/100),sq_nonneg |m|]

theorem sharp_b (ha : 111684/100000 ≤ a) (hm : |m| ≤ 9/20)
    (hn : n ≤ 1) (hb : b ≤ 9/8) (h : floorB a m n ≤ b) :
    494/1000 + 103/100*(1-n) ≤ b := by
  have hm₁ := abs_le.mp hm
  have hp : 0 < 1+m := by linarith
  have hs : 0 < 1-m^2 := by nlinarith
  have hn' : 0 ≤ 1-n := by linarith
  have h₁ : 494/1000 + (249/100)*m^2 ≤ 2*a^2/(1-m^2)-2 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hs]
    nlinarith [sq_nonneg (m^2)]
  have h₂ : 1116/1000*(1-m)*(1-n) ≤ a*((1-n)/(1+m)) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right (show 1116/1000*(1-m)*(1+m) ≤ a by nlinarith) hn']
  have hk : 494/1000 + 1116/1000*(1-n)-126/1000*(1-n)^2 ≤ b := by
    unfold floorB at h
    linarith only [h,h₁,h₂,sq_nonneg (m-9/40*(1-n)),sq_nonneg (1-n),sq_nonneg m]
  have h₀ : 1-n ≤ 13/20 := by
    by_contra! hh
    have he : 1-n ≤ 2 := by
      have hl : 494/1000 + (7/10)*(1-n) ≤ b := by
        unfold floorB at h
        have hl : 7/10 * (1-n) ≤ a*((1-n)/(1+m)) := by
          rw [← mul_div_assoc,le_div_iff₀ hp]
          linarith only [mul_le_mul_of_nonneg_right (show 7/10*(1+m) ≤ a by linarith) hn']
        linarith [sq_nonneg m]
      linarith
    nlinarith
  nlinarith

theorem strict_second (ht : 24/100 ≤ t) (ht' : t ≤ 1/4)
    (hn : n < 1) (hb : 494/1000 + 103/100*(1-n) ≤ b) :
    (1+t)*(1-n^2) < (b+t*(b^2/(1-n)-2))*b := by
  have h₀ : 0 < 1-n := by linarith
  have hp : 0 ≤ b := by linarith
  have hh (c : ℝ) : 2*c*b-c^2*(1-n) ≤ b^2/(1-n) := by
    rw [le_div_iff₀ h₀]
    nlinarith [sq_nonneg (b-c*(1-n))]
  have he : 0 ≤ b^2/(1-n)-2 := by linarith [hh (205/100)]
  have hx : 606/1000 + 766/1000*(1-n) ≤ b+t*(b^2/(1-n)-2) := by
    linarith only [hh (5/2),hb,mul_le_mul_of_nonneg_right ht he]
  have hy := mul_le_mul hx hb (by linarith) (by linarith)
  rcases le_total n (-1) with h|h
  · have hu : 1-n^2 ≤ 0 := by nlinarith
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hu).trans_lt
      (mul_pos (by linarith) (by linarith))
  have hu : 0 ≤ 1-n^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right ht' hu,hy,sq_nonneg (1-n-37/100),h₀]

#print axioms coarse
#print axioms sharp_b
#print axioms strict_second
end Winter.Numerical.Pair
