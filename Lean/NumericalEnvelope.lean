import NumericalTilt

/-!
A self-improving envelope inequality for simultaneous constraints.
For a single x in the ball put m = |qᵢ x|, a = |qᵢ(Tx)|−1 > 0
and k = a/(1+m). Assume that R T and the numerical radius are
bounded by one. Every uniform bound
  |qⱼ(Tx)| ≤ 1 + 2d + k(1−|qⱼ x|)
implies a² ≤ (1+d)(1−m²). Uniform cube approximation suffices.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace Winter.Numerical.Envelope
variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : X →L[ℝ] Y} {q : I → StrongDual ℝ X}
    {T : X →L[ℝ] X} {x z : X} {i : I}

private theorem chord_end (hn : Norming R q) (ht : radius T ≤ 1)
    (hx : ‖x‖ ≤ 1) {H : ℝ} (hH : 0 ≤ H) (hz : ‖R z‖ ≤ H)
    (hl : H < q i z)
    (hq : ∀ j, j ≠ i → (1+|q i x|) * (|q j z| - H) ≤
      (q i z-H) * (1-|q j x|)) :
    |(q i z-H) * q i (T x) + (1-q i x) * q i (T z)| ≤ (q i z-H)+(1-q i x)*H := by
  let L := q i z-H
  let m := q i x
  have hL : 0 < L := sub_pos.mpr hl
  have h₁ : 0 ≤ 1-m := sub_nonneg.mpr ((le_abs_self _).trans (((hn _ _).mp hx).2 i))
  have hi : ‖q i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro y hy
    rw [Real.norm_eq_abs]
    exact ((hn _ _).mp hy.le).2 i
  let w := L • x + (1-m) • z
  have ev (j : I) : q j w = L*q j x + (1-m)*q j z := by simp [w]
  have he : q i w = L + (1-m)*H := by rw [ev]; unfold L m; ring
  have hpos : 0 < L + (1-m)*H := by positivity
  have hw : ‖w‖ ≤ L + (1-m)*H := by
    rw [hn]
    constructor
    · unfold w
      rw [map_add,map_smul,map_smul]
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hL,abs_of_nonneg h₁]
      exact add_le_add (mul_le_of_le_one_right hL.le (((hn _ _).mp hx).1))
        (mul_le_mul_of_nonneg_left hz h₁)
    intro j
    by_cases hj : j = i
    · rw [hj,he,abs_of_pos hpos]
    rw [ev]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hL,abs_of_nonneg h₁]
    have ho : (1-m) * (|q j z| - H) ≤ L * (1-|q j x|) := by
      rcases le_total (|q j z|) H with h|h
      · exact (mul_nonpos_of_nonneg_of_nonpos h₁ (sub_nonpos.mpr h)).trans
          (mul_nonneg hL.le (sub_nonneg.mpr (((hn _ _).mp hx).2 j)))
      exact (mul_le_mul_of_nonneg_right
        (show 1-m ≤ 1+|q i x| by unfold m; linarith [neg_le_abs (q i x)])
        (sub_nonneg.mpr h)).trans (hq j hj)
    linarith only [ho]
  have h := (scaled_test T hi hpos hw he).trans (mul_le_of_le_one_right hpos.le ht)
  rwa [show q i (T w) = L*q i (T x)+(1-m)*q i (T z) by simp [w]] at h

private theorem chord (hn : Norming R q) (ht : radius T ≤ 1)
    (hx : ‖x‖ ≤ 1) {H : ℝ} (hH : 0 ≤ H) (hz : ‖R z‖ ≤ H)
    (hl : H < q i z)
    (hq : ∀ j, j ≠ i → (1+|q i x|) * (|q j z| - H) ≤
      (q i z-H) * (1-|q j x|)) :
    (q i z-H)*(q i (T x)-1) ≤ H*(1-(q i x)^2) := by
  have h := abs_le.mp (chord_end hn ht hx hH hz hl hq)
  have h' := abs_le.mp (chord_end hn ht (x := -x) (by simpa) hH hz hl
    (fun j hj => by simpa using hq j hj))
  simp only [map_neg] at h'
  have hm := abs_le.mp (((hn _ _).mp hx).2 i)
  linarith only [mul_le_mul_of_nonneg_left h.2 (show 0 ≤ 1+q i x by linarith),
    mul_le_mul_of_nonneg_left h'.1 (show 0 ≤ 1-q i x by linarith)]

private theorem approximate (hn : Norming R q) (ha : CubeApprox q)
    (ht : radius T ≤ 1) (hR : ‖R.comp T‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    {a k d : ℝ} (hp : q i (T x) = 1+a) (hk : (1+|q i x|)*k = a)
    (hk₀ : 0 ≤ k) (hd : 0 ≤ d)
    (hb : ∀ j, |q j (T x)| ≤ 1 + 2*d + k*(1-|q j x|))
    {ε : ℝ} (he : 0 < ε) (he' : ε < a) (he'' : ε < 1) :
    (a-ε)*a ≤ (1+d+ε)*(1-(q i x)^2) := by
  classical
  let y (j : I) : ℝ := if j = i then 1 else if 0 ≤ q j (T x) then -1 else 1
  have hy (j) : |y j| ≤ 1 := by unfold y; split_ifs <;> norm_num
  have hd' : 0 < d+ε := by positivity
  obtain ⟨g,hg,hg'⟩ := ha y hy (ε/(d+ε)) (by positivity)
  let z := T x + (d+ε) • g
  have hz : ‖R z‖ ≤ 1+d+ε := by
    unfold z
    rw [map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd',add_assoc]
    exact add_le_add (((R.comp T).le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hR))
      (mul_le_of_le_one_right hd'.le (((hn _ _).mp hg).1))
  have herr (j) := abs_le.mp (show |(q j g - y j)*(d+ε)| ≤ ε by
    rw [abs_mul,abs_of_pos hd']; exact (le_div_iff₀ hd').mp (hg' j))
  have ev (j) : q j z = q j (T x) + (d+ε)*q j g := by simp [z]
  have hl : a-ε ≤ q i z - (1+d+ε) := by
    rw [ev,hp]
    have h := (herr i).1
    rw [show y i = 1 from if_pos rfl] at h
    linarith only [h]
  have hm : 0 ≤ |q i x| := abs_nonneg _
  have hs (j) (hj : j ≠ i) : (1+|q i x|) * (|q j z| - (1+d+ε)) ≤
      (q i z-(1+d+ε)) * (1-|q j x|) := by
    have h₀ : 0 ≤ 1-|q j x| := sub_nonneg.mpr (((hn _ _).mp hx).2 j)
    have h : |q j z| ≤ 1 + d + k*(1-|q j x|) := by
      have h' := herr j
      have h₁ := mul_nonneg hk₀ h₀
      have h₂ := abs_le.mp (hb j)
      have h₃ := abs_le.mp (((hn _ _).mp hg).2 j)
      have h₄ := mul_le_mul_of_nonneg_left h₃.1 hd'.le
      have h₅ := mul_le_mul_of_nonneg_left h₃.2 hd'.le
      rw [ev,abs_le]
      simp only [y,if_neg hj] at h'
      split at h' <;> constructor <;> linarith
    calc
      _ ≤ (1+|q i x|) * (k*(1-|q j x|)-ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (a-ε)*(1-|q j x|) := by
        rw [mul_sub,← mul_assoc,hk]
        linarith only [mul_nonneg hm he.le,mul_nonneg (abs_nonneg (q j x)) he.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right hl h₀
  have hh := chord hn ht hx (by positivity : 0 ≤ 1+d+ε) hz
    (show 1+d+ε < q i z by linarith) hs
  rw [hp,add_sub_cancel_left] at hh
  exact (mul_le_mul_of_nonneg_right hl (by linarith)).trans hh


private theorem square_pos (hn : Norming R q) (ha : CubeApprox q)
    (ht : radius T ≤ 1) (hR : ‖R.comp T‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    {a k d : ℝ} (ha₀ : 0 < a) (hp : q i (T x) = 1+a)
    (hk : (1+|q i x|)*k = a) (hk₀ : 0 ≤ k) (hd : 0 ≤ d)
    (hb : ∀ j, |q j (T x)| ≤ 1 + 2*d + k*(1-|q j x|)) :
    a^2 ≤ (1+d)*(1-(q i x)^2) := by
  by_contra! h
  have h₁ : ContinuousAt (fun ε : ℝ => (1+d+ε)*(1-(q i x)^2)) 0 := by fun_prop
  have h₂ : ContinuousAt (fun ε : ℝ => (a-ε)*a) 0 := by fun_prop
  have hv : ∀ᶠ ε : ℝ in 𝓝 0, (1+d+ε)*(1-(q i x)^2) < (a-ε)*a :=
    h₁.eventually_lt h₂ (by simpa [sq] using h)
  have ha' : ∀ᶠ ε : ℝ in 𝓝 0, ε < a := gt_mem_nhds ha₀
  have h₀ : ∀ᶠ ε : ℝ in 𝓝 0, ε < 1 := gt_mem_nhds zero_lt_one
  have hw : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < a ∧ ε < 1 ∧
      (1+d+ε)*(1-(q i x)^2) < (a-ε)*a :=
    eventually_mem_nhdsWithin.and
      ((ha'.and (h₀.and hv)).filter_mono
        nhdsWithin_le_nhds)
  obtain ⟨_,hε,hε',hε'',h'⟩ := hw.exists
  exact h'.not_ge (approximate hn ha ht hR hx hp hk hk₀ hd hb hε hε' hε'')

theorem square (hn : Norming R q) (ha : CubeApprox q)
    (ht : radius T ≤ 1) (hR : ‖R.comp T‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    {a k d : ℝ} (ha₀ : 0 < a) (hp : |q i (T x)| = 1+a)
    (hk : (1+|q i x|)*k = a) (hk₀ : 0 ≤ k) (hd : 0 ≤ d)
    (hb : ∀ j, |q j (T x)| ≤ 1 + 2*d + k*(1-|q j x|)) :
    a^2 ≤ (1+d)*(1-|q i x|^2) := by
  rw [sq_abs]
  rcases le_total 0 (q i (T x)) with h|h
  · rw [abs_of_nonneg h] at hp
    exact square_pos hn ha ht hR hx ha₀ hp hk hk₀ hd hb
  rw [abs_of_nonpos h] at hp
  simpa only [map_neg,neg_sq] using square_pos hn ha ht hR
    (x := -x) (i := i) (by simpa) ha₀ (by simpa) (by simpa using hk) hk₀ hd
    (fun j => by simpa using hb j)

theorem step (hn : Norming R q) (ha : CubeApprox q)
    (ht : radius T ≤ 1) (hR : ‖R.comp T‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    {k d : ℝ} (hp : |q i (T x)| = 1+(1+|q i x|)*k) (hk : 0 < k) (hd : 0 ≤ d)
    (hb : ∀ j, |q j (T x)| ≤ 1 + 2*d + k*(1-|q j x|)) :
    (1+|q i x|)*k^2 ≤ (1-|q i x|)*(1+d) := by
  have h := square hn ha ht hR hx (by positivity) hp rfl hk.le hd hb
  apply le_of_mul_le_mul_left _ (show 0 < 1+|q i x| by positivity)
  linarith only [h]

#print axioms square
#print axioms step
end Winter.Numerical.Envelope
