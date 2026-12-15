import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A pointwise certificate for combining repeated independent-set
selection with five colorings of upper level sets. -/
noncomputable section
open Finset Real
namespace Winter.Coloring

def bonus (t x : ℝ) : ℝ := if t ≤ x then t else 0

private theorem interpolate {a b x c : ℝ} (hl : a ≤ x) (hr : x ≤ b) (hab : a < b)
    (ha : 8910 * exp (-a) + 6500 * a ≤ 8910 + c)
    (hb : 8910 * exp (-b) + 6500 * b ≤ 8910 + c) :
    6500 * x ≤ 8910 * (1-exp (-x)) + c := by
  let u := (b-x)/(b-a)
  let v := (x-a)/(b-a)
  have d := sub_pos.mpr hab
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hr) d.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hl) d.le
  have h : u+v=1 := by unfold u v; field_simp; ring
  have he : u*a + v*b = x := by unfold u v; field_simp; ring
  have conv := convexOn_exp.2 (Set.mem_univ (-a)) (Set.mem_univ (-b)) hu hv h
  simp only [smul_eq_mul,mul_neg,← neg_add,he] at conv
  have h₁ := add_le_add (mul_le_mul_of_nonneg_left ha hu)
    (mul_le_mul_of_nonneg_left hb hv)
  linarith only [conv,h₁,he,h,congrArg (fun y : ℝ => y*c) h]

private theorem cutoff {z m : ℝ} (hz : 0 ≤ z) (hm : 0 < m)
    (h : 1 ≤ m * (∑ i ∈ range 8, z^i / (i.factorial : ℝ))) :
    exp (-z) ≤ m := by
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hz 8) hm.le)

theorem mix_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    6500*x ≤ 8910*(1-exp (-x)) +
      210*bonus (10/15) x + 215*bonus (11/15) x + 220*bonus (12/15) x +
      222*bonus (13/15) x + 223*bonus (14/15) x := by
  have h0 : exp (-(0:ℝ)) ≤ 1 := by simp
  have h10 : exp (-(10/15)) ≤ 5135/10000 := by
    apply cutoff (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h11 : exp (-(11/15)) ≤ 4804/10000 := by
    apply cutoff (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h12 : exp (-(12/15)) ≤ 4494/10000 := by
    apply cutoff (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h13 : exp (-(13/15)) ≤ 4204/10000 := by
    apply cutoff (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h14 : exp (-(14/15)) ≤ 3933/10000 := by
    apply cutoff (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h15 : exp (-(15/15)) ≤ 3679/10000 := by
    apply cutoff (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  by_cases e10 : x ≤ 10/15
  · have base := interpolate (c := (0)) hx e10 (by norm_num)
      (by linarith only [h0]) (by linarith only [h10])
    unfold bonus
    rw [if_neg (show ¬ (11/15:ℝ) ≤ x by linarith only [e10]),if_neg (show ¬ (12/15:ℝ) ≤ x by linarith only [e10]),if_neg (show ¬ (13/15:ℝ) ≤ x by linarith only [e10]),if_neg (show ¬ (14/15:ℝ) ≤ x by linarith only [e10])]
    split <;> linarith only [base]
  by_cases e11 : x ≤ 11/15
  · have base := interpolate (c := (210*(10/15))) (le_of_not_ge e10) e11 (by norm_num)
      (by linarith only [h10]) (by linarith only [h11])
    unfold bonus
    rw [if_neg (show ¬ (12/15:ℝ) ≤ x by linarith only [e11]),if_neg (show ¬ (13/15:ℝ) ≤ x by linarith only [e11]),if_neg (show ¬ (14/15:ℝ) ≤ x by linarith only [e11])]
    rw [if_pos (show (10/15:ℝ) ≤ x by linarith only [e10])]
    split <;> linarith only [base]
  by_cases e12 : x ≤ 12/15
  · have base := interpolate (c := (210*(10/15)+215*(11/15))) (le_of_not_ge e11) e12 (by norm_num)
      (by linarith only [h11]) (by linarith only [h12])
    unfold bonus
    rw [if_neg (show ¬ (13/15:ℝ) ≤ x by linarith only [e12]),if_neg (show ¬ (14/15:ℝ) ≤ x by linarith only [e12])]
    rw [if_pos (show (10/15:ℝ) ≤ x by linarith only [e10]),if_pos (show (11/15:ℝ) ≤ x by linarith only [e11])]
    split <;> linarith only [base]
  by_cases e13 : x ≤ 13/15
  · have base := interpolate (c := (210*(10/15)+215*(11/15)+220*(12/15))) (le_of_not_ge e12) e13 (by norm_num)
      (by linarith only [h12]) (by linarith only [h13])
    unfold bonus
    rw [if_neg (show ¬ (14/15:ℝ) ≤ x by linarith only [e13])]
    rw [if_pos (show (10/15:ℝ) ≤ x by linarith only [e10]),if_pos (show (11/15:ℝ) ≤ x by linarith only [e11]),if_pos (show (12/15:ℝ) ≤ x by linarith only [e12])]
    split <;> linarith only [base]
  by_cases e14 : x ≤ 14/15
  · have base := interpolate (c := (210*(10/15)+215*(11/15)+220*(12/15)+222*(13/15))) (le_of_not_ge e13) e14 (by norm_num)
      (by linarith only [h13]) (by linarith only [h14])
    unfold bonus
    rw [if_pos (show (10/15:ℝ) ≤ x by linarith only [e10]),if_pos (show (11/15:ℝ) ≤ x by linarith only [e11]),if_pos (show (12/15:ℝ) ≤ x by linarith only [e12]),if_pos (show (13/15:ℝ) ≤ x by linarith only [e13])]
    split <;> linarith only [base]
  have e15 : x ≤ 15/15 := by linarith
  have base := interpolate (c := (210*(10/15)+215*(11/15)+220*(12/15)+222*(13/15)+223*(14/15))) (le_of_not_ge e14) e15 (by norm_num)
    (by linarith only [h14]) (by linarith only [h15])
  unfold bonus
  rw [if_pos (show (10/15:ℝ) ≤ x by linarith only [e10]),if_pos (show (11/15:ℝ) ≤ x by linarith only [e11]),if_pos (show (12/15:ℝ) ≤ x by linarith only [e12]),if_pos (show (13/15:ℝ) ≤ x by linarith only [e13]),if_pos (show (14/15:ℝ) ≤ x by linarith only [e14])]
  linarith only [base]

#print axioms mix_bound
end Winter.Coloring
