import NumericalGrid

/-!
A signed two-observation chord. Its auxiliary point may be any vector
whose base norm is controlled. In particular it need not equal Tx.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace Winter.Numerical.Pair
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : X →L[ℝ] Y} {f g : StrongDual ℝ X} {T : X →L[ℝ] X} {x z : X}

structure Model (R : X →L[ℝ] Y) (f g : StrongDual ℝ X) : Prop where
  norming : ∀ u c, ‖u‖ ≤ c ↔ ‖R u‖ ≤ c ∧ |f u| ≤ c ∧ |g u| ≤ c
  opposite : ∀ ε : ℝ, 0 < ε → ∃ u : X, ‖u‖ ≤ 1 ∧ 1 - ε ≤ f u ∧ g u ≤ -1 + ε

theorem Model.swap (h : Model R f g) : Model R g f where
  norming u c := by rw [h.norming, and_comm (a := |f u| ≤ c)]
  opposite ε he := by
    obtain ⟨u,hu,hf,hg⟩ := h.opposite ε he
    exact ⟨-u,by simpa,by rw [map_neg]; linarith,by rw [map_neg]; linarith⟩

theorem Model.neg (h : Model R f g) : Model R (-f) (-g) where
  norming u c := by simpa using h.norming u c
  opposite ε he := by
    obtain ⟨u,hu,hf,hg⟩ := h.opposite ε he
    exact ⟨-u,by simpa,by simpa using hf,by simpa using hg⟩

theorem Model.norm (h : Model R f g) : ‖f‖ ≤ 1 := by
  apply f.opNorm_le_of_unit_norm zero_le_one
  intro u hu
  rw [Real.norm_eq_abs]
  exact ((h.norming _ _).mp hu.le).2.1

theorem aux_end (h : Model R f g) (ht : radius T ≤ 1) (hx : ‖x‖ ≤ 1)
    {H : ℝ} (hH : 0 ≤ H) (hz : ‖R z‖ ≤ H) (hl : H < f z)
    (hg : -H ≤ g z) (he : (1-f x)*(g z-H) ≤ (f z-H)*(1-g x)) :
    |(f z-H) * f (T x) + (1-f x) * f (T z)| ≤ (f z-H)+(1-f x)*H := by
  let L := f z-H
  have hL : 0 < L := sub_pos.mpr hl
  obtain ⟨hr,hf,hg'⟩ := (h.norming _ _).mp hx
  have h₁ : 0 ≤ 1-f x := sub_nonneg.mpr ((le_abs_self _).trans hf)
  let w := L • x + (1-f x) • z
  have ev (q : StrongDual ℝ X) : q w = L*q x + (1-f x)*q z := by simp [w]
  have hfw : f w = L + (1-f x)*H := by rw [ev]; unfold L; ring
  have hpos : 0 < L + (1-f x)*H := by positivity
  have hw : ‖w‖ ≤ L + (1-f x)*H := by
    rw [h.norming]
    refine ⟨?_,by rw [hfw,abs_of_pos hpos],?_⟩
    · unfold w
      rw [map_add,map_smul,map_smul]
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hL,abs_of_nonneg h₁]
      exact add_le_add (mul_le_of_le_one_right hL.le hr) (mul_le_mul_of_nonneg_left hz h₁)
    rw [ev,abs_le]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hg h₁,
        mul_le_mul_of_nonneg_left (abs_le.mp hg').1 hL.le]
    unfold L
    linarith only [he]
  have h' := (scaled_test T h.norm hpos hw hfw).trans (mul_le_of_le_one_right hpos.le ht)
  rwa [show f (T w) = L*f (T x)+(1-f x)*f (T z) by simp [w]] at h'

theorem aux_chord (h : Model R f g) (ht : radius T ≤ 1) (hx : ‖x‖ ≤ 1)
    {H r : ℝ} (hH : 0 ≤ H) (hz : ‖R z‖ ≤ H) (hl : H < f z)
    (hg : -H ≤ g z) (he : g z-H ≤ (f z-H)*r)
    (hr : (1-f x)*r ≤ 1-g x) (hs : (1+f x)*r ≤ 1+g x) :
    (f z-H)*(f (T x)-1) ≤ H*(1-(f x)^2) := by
  have hm := abs_le.mp ((h.norming _ _).mp hx).2.1
  have h₁ := abs_le.mp (aux_end h ht hx hH hz hl hg (by
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 1-f x by linarith),
      mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hl.le)]))
  have h₂ := abs_le.mp (aux_end h ht (x := -x) (by simpa) hH hz hl hg (by
    rw [map_neg,map_neg]
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 1+f x by linarith),
      mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hl.le)]))
  simp only [map_neg] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁.2 (show 0 ≤ 1+f x by linarith),
    mul_le_mul_of_nonneg_left h₂.1 (show 0 ≤ 1-f x by linarith)]

theorem chord (h : Model R f g) (ht : radius T ≤ 1) (hx : ‖x‖ ≤ 1)
    {H r d : ℝ} (hH : 0 ≤ H) (hz : ‖R z‖ ≤ H) (hl : H < f z)
    (ha : 1 ≤ f (T x)) (hg : -H ≤ g z) (hd : 0 ≤ d)
    (hr₀ : 0 ≤ r) (he : g z-H ≤ 2*d+(f z-H)*r)
    (hr : (1-f x)*r ≤ 1-g x) (hs : (1+f x)*r ≤ 1+g x) :
    (f z-H)*(f (T x)-1) ≤ (H+d)*(1-(f x)^2) := by
  by_contra! hbad
  let L := f z-H
  have hL : 0 < L := sub_pos.mpr hl
  let c := 1+|r|
  have hc : 0 < c := by unfold c; positivity
  have h₁ : ContinuousAt (fun ε : ℝ => (H+(d+c*ε))*(1-(f x)^2)) 0 := by fun_prop
  have h₂ : ContinuousAt (fun ε : ℝ => (L-ε)*(f (T x)-1)) 0 := by fun_prop
  have hv : ∀ᶠ ε : ℝ in 𝓝 0, (H+(d+c*ε))*(1-(f x)^2) < (L-ε)*(f (T x)-1) :=
    h₁.eventually_lt h₂ (by simpa [L] using hbad)
  have hw : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < L ∧
      (H+(d+c*ε))*(1-(f x)^2) < (L-ε)*(f (T x)-1) :=
    eventually_mem_nhdsWithin.and
      (((gt_mem_nhds hL).and hv).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε,hε,hε',h'⟩ := hw.exists
  let a := d+c*ε
  have hp : 0 < a := by unfold a; positivity
  obtain ⟨u,hu,hu₁,hu₂⟩ := h.opposite (ε/a) (by positivity)
  let y := z + a • u
  have hy : ‖R y‖ ≤ H+a := by
    unfold y
    rw [map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    exact add_le_add hz (mul_le_of_le_one_right hp.le ((h.norming _ _).mp hu).1)
  have ev (q : StrongDual ℝ X) : q y = q z + a*q u := by simp [y]
  have hlf : L-ε ≤ f y-(H+a) := by
    rw [ev]
    have hh := mul_le_mul_of_nonneg_left hu₁ hp.le
    rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at hh
    unfold L
    linarith only [hh]
  have hg' : -(H+a) ≤ g y := by
    rw [ev]
    linarith only [hg,mul_le_mul_of_nonneg_left (abs_le.mp ((h.norming _ _).mp hu).2.2).1 hp.le]
  have hf' : g y-(H+a) ≤ (f y-(H+a))*r := by
    have hh := mul_le_mul_of_nonneg_left hu₂ hp.le
    rw [mul_add,mul_div_cancel₀ _ hp.ne'] at hh
    have he' : f y-(H+a) ≤ L := by
      rw [ev]
      unfold L
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp ((h.norming _ _).mp hu).2.1).2 hp.le]
    have hrr : L*r-(f y-(H+a))*r ≤ ε*|r| := by
      rw [← sub_mul]
      exact mul_le_mul (by linarith) (le_abs_self _) hr₀ hε.le
    rw [ev]
    unfold L at hrr
    unfold a c at *
    linarith only [hh,hrr,he,hε,mul_nonneg hε.le (abs_nonneg r)]
  have hch := aux_chord h ht hx (add_nonneg hH hp.le) hy
    (show H+a < f y by linarith) hg' hf' hr hs
  exact h'.not_ge ((mul_le_mul_of_nonneg_right hlf (sub_nonneg.mpr ha)).trans hch)

#print axioms chord
end Winter.Numerical.Pair
