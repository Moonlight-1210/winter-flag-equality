import NumericalBall
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Even zero-sum sections of the cube. At size six all distances in
[1,2] occur between the unit rays of absorbing angles. -/
noncomputable section
open Set Module
open scoped Classical
namespace Winter.CLExample
open Numerical
set_option backward.isDefEq.respectTransparency false

def zeroSum (I : Type*) [Fintype I] : Submodule ℝ (I → ℝ) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ i, x i = 0 at hx
    change ∑ i, y i = 0 at hy
    simp [Finset.sum_add_distrib,hx,hy]
  smul_mem' := by
    intro c x hx
    change ∑ i, x i = 0 at hx
    simp [← Finset.mul_sum,hx]

abbrev X (I : Type*) [Fintype I] := ↥(zeroSum I)

variable {I : Type*} [Fintype I]

def coord (i : I) : StrongDual ℝ (X I) :=
  (ContinuousLinearMap.proj i).comp (zeroSum I).subtypeL

theorem sum_zero (x : X I) : ∑ i, x.val i = 0 := x.property

theorem coord_le (i : I) (x : X I) : |x.val i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm x.val i

theorem coord_norm (i : I) : ‖coord i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
  intro x hx
  rw [Real.norm_eq_abs]
  exact (coord_le i x).trans_eq hx

theorem norm_bound {x : X I} {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |x.val i| ≤ a) : ‖x‖ ≤ a := by
  apply (pi_norm_le_iff_of_nonneg ha).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact h i

/-- A single slack coordinate is impossible by parity. -/
theorem second_slack (he : Even (Fintype.card I)) (x : X I) (hx : ‖x‖ ≤ 1) (i : I)
    (hi : |x.val i| < 1) : ∃ j, j ≠ i ∧ |x.val j| < 1 := by
  by_contra! h
  let S := Finset.univ.filter fun j => x.val j = 1
  have hm (j : I) : x.val j = (if x.val j = 1 then (2:ℝ) else 0) - 1 +
      if j = i then x.val i+1 else 0 := by
    by_cases hj : j = i
    · subst j
      rw [if_neg (by linarith [abs_lt.mp hi] : x.val i ≠ 1),if_pos rfl]
      ring
    rw [if_neg hj]
    have hj' := le_antisymm ((coord_le j x).trans hx) (h j hj)
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hj' with h|h <;> norm_num [h]
  obtain ⟨n,hn⟩ := he
  have hs := sum_zero x
  rw [Finset.sum_congr rfl (fun j _ => hm j),Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_filter] at hs
  simp [hn] at hs
  change (S.card:ℝ) * 2 - _ + _ = 0 at hs
  have h₁ : S.card < n := by exact_mod_cast (show (S.card:ℝ) < n by linarith [abs_lt.mp hi])
  have h₂ : n < S.card+1 := by exact_mod_cast (show (n:ℝ) < S.card+1 by linarith [abs_lt.mp hi])
  omega

def B (I : Type*) [Fintype I] := Metric.closedBall (0 : X I) 1

theorem mem_B {x : X I} : x ∈ B I ↔ ‖x‖ ≤ 1 := by simp [B,Metric.mem_closedBall]

theorem extreme_sign (he : Even (Fintype.card I)) {x : X I} (hx : x ∈ (B I).extremePoints ℝ)
    (i : I) : |x.val i| = 1 := by
  have hn := mem_B.mp hx.1
  refine ((coord_le i x).trans hn).eq_of_not_lt ?_
  intro hi
  obtain ⟨j,hji,hj⟩ := second_slack he x hn i hi
  let t := min (1-|x.val i|) (1-|x.val j|)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  let v : X I := ⟨fun k => (if k=i then t else 0)-(if k=j then t else 0),
    by change ∑ k, ((if k=i then t else 0)-(if k=j then t else 0)) = 0
       simp [Finset.sum_sub_distrib]⟩
  have hb (k : I) : |x.val k| + |v.val k| ≤ 1 := by
    change |x.val k| + |(if k=i then t else 0)-(if k=j then t else 0)| ≤ 1
    by_cases h : k = i
    · subst k
      rw [if_pos rfl,if_neg hji.symm,sub_zero,abs_of_pos ht]
      linarith [show t ≤ 1-|x.val i| from min_le_left _ _]
    by_cases hh : k = j
    · subst k
      rw [if_pos rfl,if_neg hji,zero_sub,abs_neg,abs_of_pos ht]
      linarith [show t ≤ 1-|x.val j| from min_le_right _ _]
    rw [if_neg h,if_neg hh,sub_zero,abs_zero,add_zero]
    exact (coord_le k x).trans hn
  have hp : x+v ∈ B I := mem_B.mpr (norm_bound zero_le_one
    (fun k => (abs_add_le _ _).trans (hb k)))
  have hm : x-v ∈ B I := mem_B.mpr (norm_bound zero_le_one
    (fun k => (abs_sub _ _).trans (hb k)))
  have hv : x+v = x := hx.2 hp hm ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by module⟩
  have hzero : v = 0 := add_left_cancel (hv.trans (add_zero x).symm)
  have hz := congrArg (fun y : X I => y.val i) hzero
  change (if i=i then t else 0)-(if i=j then t else 0) = 0 at hz
  rw [if_pos rfl,if_neg hji.symm,sub_zero] at hz
  exact ht.ne' hz

theorem index_one [Nontrivial (X I)] (he : Even (Fintype.card I)) : index (X I) = 1 := by
  let _ : ProperSpace (X I) := FiniteDimensional.proper ℝ _
  apply le_antisymm index_le_one
  apply lower_index
  intro T ht
  rw [← ht]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (radius_nonneg _)
  intro x hx
  apply norm_bound (radius_nonneg _)
  intro i
  apply closure_bound T (coord_norm i)
  have hc : IsCompact (B I) := isCompact_closedBall _ _
  have hv : Convex ℝ (B I) := convex_closedBall _ _
  have hm : (B I).extremePoints ℝ ⊆ saturated (coord i) :=
    fun _ h => ⟨mem_B.mp h.1,extreme_sign he h i⟩
  apply closure_mono (convexHull_mono hm)
  rw [closure_convexHull_extremePoints hc hv]
  exact mem_B.mpr hx.le

abbrev Z := X (Fin 6)
def p (t : ℝ) : Z := ⟨![1,1,-t,-t,t-1,t-1],by
  change ∑ i : Fin 6, (![1,1,-t,-t,t-1,t-1] : Fin 6 → ℝ) i = 0
  simp [Fin.sum_univ_succ]; ring⟩
def q (t : ℝ) : Z := ⟨![-t,-t,1,1,t-1,t-1],by
  change ∑ i : Fin 6, (![-t,-t,1,1,t-1,t-1] : Fin 6 → ℝ) i = 0
  simp [Fin.sum_univ_succ]; ring⟩

theorem example_family (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    index Z = 1 ∧ ‖p t‖ = 1 ∧ ‖q t‖ = 1 ∧ ‖p t - q t‖ = 1+t ∧
    ∀ z : Z, 2 ≤ ‖z‖ + ‖p t - z‖ + ‖q t - z‖ := by
  have hp : ‖p t‖ = 1 := by
    apply le_antisymm (norm_bound zero_le_one ?_)
    · simpa [p] using coord_le 0 (p t)
    intro i
    fin_cases i <;> norm_num [p,abs_le] <;> constructor <;> linarith [ht.1,ht.2]
  have : Nontrivial Z := ⟨p t,0,by intro h; rw [h,norm_zero] at hp; norm_num at hp⟩
  refine ⟨index_one (by exact ⟨3,rfl⟩),hp,?_,?_,?_⟩
  · apply le_antisymm (norm_bound zero_le_one ?_)
    · simpa [q] using coord_le 2 (q t)
    intro i
    fin_cases i <;> norm_num [q,abs_le] <;> constructor <;> linarith [ht.1,ht.2]
  · apply le_antisymm (norm_bound (by linarith [ht.1]) ?_)
    · have h := le_abs_self ((p t - q t).val 0) |>.trans (coord_le 0 (p t - q t))
      change 1 - -t ≤ _ at h
      linarith
    intro i
    change |(p t).val i - (q t).val i| ≤ _
    fin_cases i <;> norm_num [p,q,abs_le] <;> linarith [ht.1]
  intro z
  have hs := sum_zero z
  simp [Fin.sum_univ_succ] at hs
  have h₀ : 1-z.val 0 ≤ ‖p t - z‖ := (le_abs_self _).trans (coord_le 0 (p t - z))
  have h₁ : 1-z.val 1 ≤ ‖p t - z‖ := (le_abs_self _).trans (coord_le 1 (p t - z))
  have h₂ : 1-z.val 2 ≤ ‖q t - z‖ := (le_abs_self _).trans (coord_le 2 (q t - z))
  have h₃ : 1-z.val 3 ≤ ‖q t - z‖ := (le_abs_self _).trans (coord_le 3 (q t - z))
  linarith [abs_le.mp (coord_le 4 z),abs_le.mp (coord_le 5 z)]

#print axioms index_one
#print axioms example_family
end Winter.CLExample
