import NumericalSimultaneous

/-! Chords reaching the two saturating levels. The auxiliary point
may violate other coordinate constraints when there is enough slack
in those coordinates at the original vector. -/
noncomputable section
open Set
namespace Winter.Numerical
variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : X →L[ℝ] Y} {q : I → StrongDual ℝ X} {x z : X} {i : I}

theorem scaled_test (T : X →L[ℝ] X) {f : StrongDual ℝ X} (hf : ‖f‖ ≤ 1)
    {w : X} {b : ℝ} (hb : 0 < b) (hw : ‖w‖ ≤ b) (he : f w = b) :
    |f (T w)| ≤ b * radius T := by
  have hs : b⁻¹ • w ∈ saturated f := by
    refine ⟨?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb,mul_one]
      exact hw
    rw [map_smul,smul_eq_mul,he,inv_mul_cancel₀ hb.ne',abs_one]
  have h := saturated_bound T hf hs
  rwa [map_smul,map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb] at h

private theorem tilted_end (hn : Norming R q) (hx : ‖x‖ ≤ 1)
    (hR : ‖R z‖ ≤ 1) (hl : 183/100 ≤ q i z) (hm : |q i x| ≤ 3/10)
    (hs : ∀ j, j ≠ i → |q j z| ≤ 1 + 3/5 * (1 - |q j x|)) (T : X →L[ℝ] X) :
    |(q i z-1) * q i (T x) + (1-q i x) * q i (T z)| ≤ (q i z - q i x) * radius T := by
  let l := q i z
  let m := q i x
  change 183/100 ≤ l at hl
  change |m| ≤ 3/10 at hm
  have hm' := abs_le.mp hm
  have ha : 0 ≤ l-1 := by linarith
  have hb : 0 ≤ 1-m := by linarith
  have hq : ‖q i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro u hu
    rw [Real.norm_eq_abs]
    exact ((hn _ _).mp hu.le).2 i
  let w := (l-1) • x + (1-m) • z
  have ev (j) : q j w = (l-1)*q j x + (1-m)*q j z := by simp [w]
  have he : q i w = l-m := by rw [ev]; unfold m l; ring
  have hw : ‖w‖ ≤ l-m := by
    rw [hn]
    constructor
    · unfold w
      rw [map_add,map_smul,map_smul]
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
      linarith [mul_le_mul_of_nonneg_left ((hn _ _).mp hx).1 ha,
        mul_le_mul_of_nonneg_left hR hb]
    intro j
    by_cases hj : j = i
    · rw [hj,he,abs_of_nonneg (by linarith : 0 ≤ l-m)]
    rw [ev]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    have hc : (1-m)*(3/5) ≤ l-1 := by linarith
    have hd := sub_nonneg.mpr (((hn _ _).mp hx).2 j)
    linarith only [mul_le_mul_of_nonneg_left (hs j hj) hb,
      mul_le_mul_of_nonneg_right hc hd]
  have h := scaled_test T hq (by linarith : 0 < l-m) hw he
  rwa [show q i (T w) = (l-1) * q i (T x) + (1-m) * q i (T z) by simp [w]] at h

theorem tilted_chord (hn : Norming R q) (hx : ‖x‖ ≤ 1)
    (hR : ‖R z‖ ≤ 1) (hl : 183/100 ≤ q i z) (hm : |q i x| ≤ 3/10)
    (hs : ∀ j, j ≠ i → |q j z| ≤ 1 + 3/5 * (1 - |q j x|)) (T : X →L[ℝ] X) :
    (q i z - 1) * q i (T x) ≤ (q i z - (q i x)^2) * radius T := by
  have hp := (abs_le.mp (tilted_end hn hx hR hl hm hs T)).2
  have hn' := (abs_le.mp (tilted_end hn (x := -x) (by simpa) hR hl (by simpa)
    (fun j hj => by simpa using hs j hj) T)).1
  simp only [map_neg] at hn'
  have hm' := abs_le.mp hm
  linarith only [mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 1+q i x),
    mul_le_mul_of_nonneg_left hn' (by linarith : 0 ≤ 1-q i x)]

/-- A convenient affine majorant for the upper half of the ellipse. -/
theorem tilt_majorant {p m : ℝ} (hm : |m| ≤ 1)
    (h : p ≤ 9/20 ∨ (p-9/20)^2 ≤ (9/20)*(29/40)*(1-m^2)) :
    p + (1/2)*|m| ≤ 63/50 := by
  rcases h with h|h
  · linarith
  have hsq : (p-9/20+(1/2)*|m|)^2 ≤ 261/400 := by
    nlinarith only [h,sq_nonneg (p-9/20-(1/2)*|m|),sq_abs m,sq_nonneg m]
  by_contra! h'
  have hlt : 81/100 < p-9/20+(1/2)*|m| := by linarith
  nlinarith

#print axioms tilted_chord
#print axioms tilt_majorant
end Winter.Numerical

namespace Winter.Numerical
variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : X →L[ℝ] Y} {q : I → StrongDual ℝ X} {x : X} {i : I}

theorem tilt_vector (hn : Norming R q) (ha : CubeApprox q)
    {T : X →L[ℝ] X} (hbase : ‖R.comp T‖ ≤ 9/20) (hT : ‖T‖ = 1)
    (hx : ‖x‖ ≤ 1) (hi : 999/1000 < q i (T x))
    (hma : ∀ j, |q j (T x)| + (1/2)*|q j x| ≤ 63/50) :
    ∃ z : X, ‖R z‖ ≤ 1 ∧ 183/100 ≤ q i z ∧
      ∀ j, j ≠ i → |q j z| ≤ 1 + 3/5 * (1 - |q j x|) := by
  classical
  let y (j : I) := if j = i then 1 else -q j (T x)
  have hy (j : I) : |y j| ≤ 1 := by
    have ht : ‖T x‖ ≤ 1 := (T.le_opNorm _).trans (by rw [hT,one_mul]; exact hx)
    by_cases h : j = i <;> simp [y,h,((hn _ _).mp ht).2 j]
  obtain ⟨g,hg,hg'⟩ := ha y hy (1/1000) (by norm_num)
  let z := (20/13:ℝ) • (T x + (1/5:ℝ) • g)
  have he (j) : q j z = (20/13) * (q j (T x) + (1/5) * q j g) := by simp [z,mul_add]
  refine ⟨z,?_,?_,?_⟩
  · have hr : ‖R (T x)‖ ≤ 9/20 := ((R.comp T).le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hbase)
    unfold z
    rw [map_smul,map_add,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<20/13)]
    have hh := norm_add_le (R (T x)) ((1/5:ℝ) • R g)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/5)] at hh
    linarith [((hn _ _).mp hg).1]
  · rw [he]
    have h := (abs_le.mp (hg' i)).1
    simp only [y,if_pos rfl] at h
    linarith
  intro j hj
  have hc := abs_le.mp (hg' j)
  simp only [y,if_neg hj] at hc
  rw [he,abs_le]
  constructor <;> linarith only [hc.1,hc.2,hma j,neg_le_abs (q j (T x)),
    le_abs_self (q j (T x)),abs_nonneg (q j x)]

theorem tilt_contradiction (hn : Norming R q) (ha : CubeApprox q)
    {T : X →L[ℝ] X} (hbase : ‖R.comp T‖ ≤ radius T) (hT : ‖T‖ = 1)
    (ht : radius T < 9/20)
    (hel : ∀ j, ∀ u : X, ‖u‖ ≤ 1 → |q j (T u)| ≤ 9/20 ∨
      (|q j (T u)|-9/20)^2 ≤ (9/20)*(29/40)*(1-(q j u)^2)) : False := by
  obtain ⟨i,x,hx,hi⟩ := near_coordinate hn hT (by norm_num : (999:ℝ)/1000 < 1)
    (by linarith)
  have hm : |q i x| ≤ 3/10 := by
    have hi' : 999/1000 < |q i (T x)| := hi.trans_le (le_abs_self _)
    have h := (hel i x hx).resolve_left (by linarith)
    by_contra! h'
    nlinarith [sq_abs (q i x)]
  obtain ⟨z,hR,hl,hs⟩ := tilt_vector hn ha (hbase.trans ht.le) hT hx hi
    (fun j => tilt_majorant (((hn _ _).mp hx).2 j) (hel j x hx))
  have hh := tilted_chord hn hx hR hl hm hs T
  have hrt := radius_nonneg T
  linarith only [hh,mul_nonneg (sq_nonneg (q i x)) hrt,
    mul_le_mul_of_nonneg_left ht.le (show 0 ≤ q i z by linarith),
    mul_le_mul_of_nonneg_left hi.le (show 0 ≤ q i z-1 by linarith),hl]

#print axioms tilt_vector
#print axioms tilt_contradiction
end Winter.Numerical
