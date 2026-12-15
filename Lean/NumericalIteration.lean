import NumericalEnvelope

/-!
A certificate for the simultaneous lower bound. Each admissible
coordinate generates all the inequalities in Lines P. If every
coordinate satisfies these with an additive error δ, then the same
is true with δ/2. The argument avoids a supremum over the index set.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace Winter.Numerical.Envelope

def Lines (P : ℝ → ℝ → Prop) (m a δ : ℝ) : Prop :=
  ∀ u v, P u v → a ≤ v + δ + u*(1-m)

def Certificate (P : ℝ → ℝ → Prop) (K : ℝ) : Prop :=
  (∀ u v, P u v → 0 ≤ u ∧ 0 ≤ v) ∧
  ∀ k : ℝ, 0 ≤ k → k ≤ K →
    ∃ p : ℝ, 0 ≤ p ∧
      (∀ m a δ, Lines P m a δ → a ≤ p + δ + k*(1-m)) ∧
      (∀ u v, P u v → (1+p/2)*(2*k-v) ≤ (2*u+v)*k^2)

theorem interpolate {P : ℝ → ℝ → Prop} {u v w z : ℝ}
    (h₁ : P u v) (h₂ : P w z) (h : u < w)
    {k : ℝ} (hl : u ≤ k) (hr : k ≤ w) :
    ∀ m a δ, Lines P m a δ →
      a ≤ (v*(w-k)+z*(k-u))/(w-u) + δ + k*(1-m) := by
  intro m a δ hL
  rw [← sub_le_iff_le_add,← sub_le_iff_le_add,le_div_iff₀ (sub_pos.mpr h)]
  linarith only [mul_le_mul_of_nonneg_right (hL u v h₁) (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_right (hL w z h₂) (sub_nonneg.mpr hl)]

private theorem contract {k m p δ u v : ℝ} (hk : 0 ≤ k) (hp : 0 ≤ p)
    (hd : 0 ≤ δ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : (1+m)*k^2 ≤ (1-m)*(1+(p+δ)/2))
    (h₀ : (1+p/2)*(2*k-v) ≤ (2*u+v)*k^2) :
    (1+m)*k ≤ v + δ/2 + u*(1-m) := by
  let H := 1+(p+δ)/2
  have hH : 0 < H := by unfold H; positivity
  have h₁ : H * (2*k-(v+δ/2)) ≤ (2*u+(v+δ/2))*k^2 := by
    have hh : 2*k ≤ 1+p/2+v+δ/2+k^2 := by linarith [sq_nonneg (k-1)]
    unfold H
    linarith only [h₀,mul_le_mul_of_nonneg_left hh hd]
  change (1+m)*k^2 ≤ (1-m)*H at h
  apply le_of_mul_le_mul_left _ (show 0 < H+k^2 by positivity)
  linarith only [h₁,mul_le_mul_of_nonneg_left h (add_nonneg hk hu)]

variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R : X →L[ℝ] Y} {q : I → StrongDual ℝ X}
    {T : X →L[ℝ] X} {x : X} {P : ℝ → ℝ → Prop} {K : ℝ}

theorem halve (hn : Norming R q) (ha : CubeApprox q) (ht : radius T ≤ 1)
    (hR : ‖R.comp T‖ ≤ 1) (hT : ‖T‖ ≤ 1+K)
    (hP : Certificate P K) (hx : ‖x‖ ≤ 1) {δ : ℝ} (hd : 0 ≤ δ)
    (hh : ∀ j, Lines P |q j x| (|q j (T x)|-1) δ) :
    ∀ i, Lines P |q i x| (|q i (T x)|-1) (δ/2) := by
  intro i u v huv
  have hm := ((hn _ _).mp hx).2 i
  obtain ⟨hu,hv⟩ := hP.1 u v huv
  by_cases hl : |q i (T x)| ≤ 1
  · exact (sub_nonpos.mpr hl).trans (add_nonneg (add_nonneg hv (by positivity))
      (mul_nonneg hu (sub_nonneg.mpr hm)))
  let m := |q i x|
  let k := (|q i (T x)|-1)/(1+m)
  have hm' : 0 ≤ m := abs_nonneg _
  have hd' : 0 < 1+m := by positivity
  have hk : 0 < k := div_pos (sub_pos.mpr (lt_of_not_ge hl)) hd'
  have he : (1+m)*k = |q i (T x)|-1 := mul_div_cancel₀ _ hd'.ne'
  have hb : |q i (T x)| ≤ 1+K := ((hn _ _).mp ((T.le_opNorm x).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hT))).2 i
  have hk' : k ≤ K := by linarith only [hb,he,mul_nonneg hm' hk.le]
  obtain ⟨p,hp,hf,hg⟩ := hP.2 k hk.le hk'
  have hh' (j) : |q j (T x)| ≤ 1 + 2*((p+δ)/2) + k*(1-|q j x|) := by
    linarith only [hf _ _ _ (hh j)]
  have hh'' : |q i (T x)| = 1+(1+|q i x|)*k := by unfold m at he; linarith
  have H := step hn ha ht hR hx hh'' hk (by positivity : 0 ≤ (p+δ)/2) hh'
  rw [← he]
  exact contract hk.le hp hd hu hv H (hg _ _ huv)


theorem all_lines (hn : Norming R q) (ha : CubeApprox q) (ht : radius T ≤ 1)
    (hR : ‖R.comp T‖ ≤ 1) (hT : ‖T‖ ≤ 1+K)
    (hP : Certificate P K) (hK : 0 ≤ K) (hx : ‖x‖ ≤ 1) :
    ∀ i, Lines P |q i x| (|q i (T x)|-1) 0 := by
  have h (n : ℕ) : ∀ i, Lines P |q i x| (|q i (T x)|-1) (K*(1/2)^n) := by
    induction n with
    | zero =>
      intro i u v huv
      have ht' : ‖T x‖ ≤ 1+K := (T.le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hT)
      obtain ⟨hu,hv⟩ := hP.1 u v huv
      have hh := mul_nonneg hu (sub_nonneg.mpr (((hn _ _).mp hx).2 i))
      rw [pow_zero,mul_one]
      linarith only [((hn _ _).mp ht').2 i,hh,hv]
    | succ n ih =>
      rw [pow_succ,← mul_assoc,← div_eq_mul_one_div]
      exact halve hn ha ht hR hT hP hx (by positivity) ih
  intro i u v huv
  have hl : Tendsto (fun n : ℕ => K*(1/2)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul K
  exact ge_of_tendsto' ((tendsto_const_nhds.add hl).add tendsto_const_nhds) (fun n => h n i u v huv)

theorem normalized (hn : Norming R q) (ha : CubeApprox q) (ht : radius T ≤ 1)
    (hR : ‖R.comp T‖ ≤ 1) (hT : ‖T‖ ≤ 1+K)
    (hP : Certificate P K) {v : ℝ} (hv : P 0 v) (hK : v ≤ K) :
    ‖T‖ ≤ 1+v := by
  have hv' := (hP.1 _ _ hv).2
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  apply (hn _ _).mpr
  constructor
  · exact ((R.comp T).le_opNorm x).trans
      (by rw [hx,mul_one]; exact hR.trans (le_add_of_nonneg_right hv'))
  intro i
  have h := all_lines hn ha ht hR hT hP (hv'.trans hK) hx.le i 0 v hv
  linarith

theorem lower_radius (hn : Norming R q) (ha : CubeApprox q)
    (hR : ‖R.comp T‖ ≤ radius T) (hT : ‖T‖ = 1)
    (hP : Certificate P K) {v : ℝ} (hv : P 0 v) (hK : v < K) :
    1/(1+v) ≤ radius T := by
  have hv' := (hP.1 _ _ hv).2
  by_contra! h
  rw [lt_div_iff₀ (by positivity)] at h
  let e := min (K-v) (1-radius T*(1+v))
  have he : 0 < e := lt_min (sub_pos.mpr hK) (sub_pos.mpr h)
  let c := 1+v+e
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1+K := by unfold c; linarith only [show e ≤ K-v from min_le_left _ _]
  have hrad : c*radius T ≤ 1 := by
    have hh := mul_le_of_le_one_right he.le ((radius_le T).trans_eq hT)
    unfold c
    linarith only [hh,show e ≤ 1-radius T*(1+v) from min_le_right _ _]
  let S := c • T
  have hs : radius S ≤ 1 := by
    apply Real.sSup_le _ zero_le_one
    rintro _ ⟨x,f,hx,hf,hfx,rfl⟩
    change |f (c • T x)| ≤ _
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left (value_le T hx hf hfx) hc.le).trans hrad
  have hb : ‖R.comp S‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro x hx
    change ‖R (c • T x)‖ ≤ _
    rw [map_smul,norm_smul_of_nonneg hc.le]
    exact (mul_le_mul_of_nonneg_left (((R.comp T).le_opNorm x).trans
      (by rw [hx,mul_one]; exact hR)) hc.le).trans hrad
  have heq : ‖S‖ = c := by unfold S; rw [norm_smul_of_nonneg hc.le T,hT,mul_one]
  have hh := normalized hn ha hs hb (heq.trans_le hc') hP hv hK.le
  rw [heq] at hh
  unfold c at hh
  linarith

theorem lower_bound [Nontrivial X] (hn : Norming R q) (ha : CubeApprox q)
    (hR : ∀ T : X →L[ℝ] X, ‖R.comp T‖ ≤ radius T)
    (hP : Certificate P K) {v : ℝ} (hv : P 0 v) (hK : v < K) :
    1/(1+v) ≤ index X :=
  lower_index fun T hT => lower_radius hn ha (hR T) hT hP hv hK

#print axioms lower_radius
#print axioms lower_bound
end Winter.Numerical.Envelope
