import NumericalPairChord
import NumericalPairScalar

/-!
The second iterate enforces a compatibility condition between the two rows.
It is obtained by applying the first chord argument to T(x+tTx).
-/
noncomputable section
open Set Filter
open scoped Topology
namespace Winter.Numerical.Pair
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : X →L[ℝ] Y} {f g : StrongDual ℝ X} {T : X →L[ℝ] X} {x z : X}

variable {a b m n t : ℝ}

theorem initial (h : Model R f g) (ht : radius T ≤ 1) (hx : ‖x‖ ≤ 1)
    (hy : ‖R (T x)‖ ≤ 1) (ha : 111684/100000 ≤ a)
    (hf : f (T x) = 1+a) (hg : g (T x) = 1+b) (hg' : 0 ≤ g (T x))
    (hb : b ≤ 9/8) (hm : f x = m) (hn : g x = -n) (hn' : 0 ≤ n) :
    |m| ≤ 9/20 ∧ |m| < n ∧ n < 1 ∧ floorB a m n ≤ b := by
  obtain ⟨-,hu,hv⟩ := (h.norming _ _).mp hx
  rw [hm] at hu
  rw [hn,abs_neg] at hv
  have hn₁ : n ≤ 1 := (le_abs_self _).trans hv
  let r := (1-|n|)/(1+|m|)
  have hr : 0 ≤ r := div_nonneg (by linarith) (by positivity)
  let d := max 0 ((b-a*r)/2)
  have hd : 0 ≤ d := le_max_left _ _
  have hr' : (1+|m|)*r = 1-|n| := mul_div_cancel₀ _ (by positivity)
  have hw : (1-f x)*r ≤ 1-g x := by
    rw [hm,hn]
    linarith only [hr',mul_le_mul_of_nonneg_right (neg_le_abs m) hr,neg_le_abs n]
  have hw' : (1+f x)*r ≤ 1+g x := by
    rw [hm,hn]
    linarith only [hr',mul_le_mul_of_nonneg_right (le_abs_self m) hr,le_abs_self n]
  have hc := chord h ht hx zero_le_one hy (by linarith) (by linarith)
    (by linarith) hd hr (by linarith only [hf,hg,(show (b-a*r)/2 ≤ d from le_max_right _ _),congrArg (· * r) hf]) hw hw'
  rw [hf,hm] at hc
  obtain ⟨hm',hu',hb'⟩ := coarse ha hu hv hb (d := d) rfl (by linarith only [hc])
  rw [abs_of_nonneg hn'] at hu'
  have hh : n < 1 := hn₁.lt_of_ne (by
    intro he
    have hv' := saturated_bound T h.swap.norm (x := x) ⟨hx,by rw [hn,he]; norm_num⟩
    linarith [le_abs_self (g (T x))])
  refine ⟨hm',hu',hh,?_⟩
  have hma := abs_le.mp hm'
  have hrp : 0 < 1+m := by linarith
  let u := (1-n)/(1+m)
  have hu₀ : 0 ≤ u := div_nonneg (by linarith) hrp.le
  have hu₁ : (1+m)*u = 1-n := mul_div_cancel₀ _ hrp.ne'
  have hru : (1-f x)*u ≤ 1-g x := by
    rw [hm,hn]
    apply le_of_mul_le_mul_left _ hrp
    rw [← mul_assoc,mul_comm (1+m),mul_assoc,hu₁]
    linarith [neg_le_abs m]
  have hsu : (1+f x)*u ≤ 1+g x := by rw [hm,hn]; linarith
  let e := max 0 ((b-a*u)/2)
  have he : 0 ≤ e := le_max_left _ _
  have hc' := chord h ht hx zero_le_one hy (by linarith) (by linarith)
    (by linarith) he hu₀ (by linarith only [hg,(show (b-a*u)/2 ≤ e from le_max_right _ _),congrArg (· * u) hf]) hru hsu
  rw [hf,hm] at hc'
  have he' : e = (b-a*u)/2 := by
    apply max_eq_right
    by_contra! he
    have ee : e = 0 := max_eq_left he.le
    rw [ee] at hc'
    nlinarith
  rw [he'] at hc'
  change 2*a^2/(1-m^2)-2+a*u ≤ b
  rw [← le_sub_iff_add_le, sub_le_iff_le_add, div_le_iff₀ (by nlinarith : 0 < 1-m^2)]
  linarith only [hc']

theorem second_values (h : Model R f g) (ht : radius T ≤ 1) (hx : ‖x‖ ≤ 1)
    (hy : ‖R (T x)‖ ≤ 1) (ha : 111684/100000 ≤ a)
    (hf : f (T x) = 1+a) (hg : g (T x) = 1+b)
    (hm : f x = m) (hn : g x = -n)
    (hm' : |m| ≤ 9/20) (hn' : |m| < n) (hn₁ : n < 1)
    (hb : b ≤ a) (hb' : 494/1000+103/100*(1-n) ≤ b)
    (hfloor : floorB a m n ≤ b) :
    f (T (T x)) ≤ 1-a^2/(1-m) ∧ b^2/(1-n)-1 ≤ g (T (T x)) := by
  have hma := abs_le.mp hm'
  have hp : 0 < 1+m := by linarith
  have hn₀ : 0 ≤ n := (abs_nonneg _).trans hn'.le
  have hb₀ : 0 < b := by linarith
  constructor
  · have hh : (1-f x)*(g (T x)-1) ≤ (f (T x)-1)*(1-g x) := by
      rw [hf,hg,hm,hn]
      linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-m by linarith),
        mul_le_mul_of_nonneg_left (show 1-m ≤ 1+n by linarith [neg_le_abs m]) (show 0 ≤ a by linarith)]
    have he := (abs_le.mp (aux_end h ht hx zero_le_one hy (by linarith) (by linarith) hh)).2
    rw [hf,hm] at he
    rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < 1-m)]
    linarith only [he]
  have hh : (1-g (-x))*(f (T x)-1) ≤ (g (T x)-1)*(1-f (-x)) := by
    rw [map_neg,map_neg,hf,hg,hm,hn]
    have hh : a*((1-n)/(1+m)) ≤ b := by
      unfold floorB at hfloor
      have hh : 2 ≤ 2*a^2/(1-m^2) := (le_div_iff₀ (by nlinarith)).mpr (by nlinarith)
      linarith
    rw [← mul_div_assoc,div_le_iff₀ hp] at hh
    linarith only [hh]
  have he := (abs_le.mp (aux_end h.swap ht (x := -x) (by simpa) zero_le_one hy
    (by linarith) (by linarith) hh)).1
  rw [map_neg,map_neg,map_neg,hg,hn] at he
  rw [sub_le_iff_le_add,div_le_iff₀ (by linarith : 0 < 1-n)]
  linarith only [he]

def left (a m n t : ℝ) :=
  (1+t + (a - t*(a^2/(1-m)))/2)*(1-n^2)

def right (b m n t : ℝ) :=
  (b+t*(b^2/(1-n)-2))*(b+(1-m)*(1-n)/2)

theorem compatibility (h : Model R f g) (ht : radius T ≤ 1) (hx : ‖x‖ ≤ 1)
    (hR : ‖R.comp T‖ ≤ 1) (hT : ‖T‖ ≤ 1+9/8)
    (ha : 111684/100000 ≤ a) (ha' : a ≤ 9/8)
    (hf : f (T x) = 1+a) (hg : g (T x) = 1+b) (hg' : 0 ≤ g (T x))
    (hb : b ≤ a) (hm : f x = m) (hn : g x = -n) (hn' : 0 ≤ n)
    (ht₀ : 24/100 ≤ t) (ht₁ : t ≤ 1/4) :
    |m| ≤ 9/20 ∧ |m| < n ∧ n < 1 ∧ floorB a m n ≤ b ∧
      right (floorB a m n) m n t ≤ left a m n t := by
  have hrt (x) : ‖R (T x)‖ ≤ ‖x‖ := ((R.comp T).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) hR)
  have hy := (hrt x).trans hx
  obtain ⟨h₀,h₁,h₂,h₃⟩ := initial h ht hx hy ha hf hg hg' (hb.trans ha') hm hn hn'
  refine ⟨h₀,h₁,h₂,h₃,?_⟩
  have hb' := sharp_b ha h₀ h₂.le (hb.trans ha') h₃
  obtain ⟨hs₁,hs₂⟩ := second_values h ht hx hy ha hf hg hm hn h₀ h₁ h₂ hb hb' h₃
  have hma := abs_le.mp h₀
  have ht' : 0 ≤ t := by linarith
  have hn₁ : 0 < 1-n := by linarith
  let z := T (x+t • T x)
  have hz : ‖R z‖ ≤ 1+t := by
    apply (hrt _).trans
    rw [h.norming]
    constructor
    · rw [map_add,map_smul]
      apply (norm_add_le _ _).trans
      rw [norm_smul_of_nonneg ht']
      exact add_le_add ((h.norming _ _).mp hx).1 (mul_le_of_le_one_right ht' hy)
    rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hf,hg,hm,hn,
      abs_le,abs_le]
    constructor <;> constructor <;> nlinarith
  have ev (p : StrongDual ℝ X) : p z = p (T x) + t*p (T (T x)) := by simp [z]
  let B := floorB a m n
  have hB := sharp_b ha h₀ h₂.le (h₃.trans (hb.trans ha')) (le_refl B)
  have hp : 0 < B := by unfold B; linarith
  let L := B+t*(B^2/(1-n)-2)
  have hL : (1+t)*(1-n^2) < L*B := strict_second ht₀ ht₁ h₂ hB
  have hL' : 0 < L := pos_of_mul_pos_left
    (lt_trans (mul_pos (by linarith) (by nlinarith : 0 < 1-n^2)) hL) hp.le
  have hL₁ : L ≤ g z-(1+t) := by
    rw [ev,hg]
    unfold L
    have hh : B^2/(1-n)-1 ≤ g (T (T x)) := by
      have hh := div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le (show B ≤ b from h₃) 2) hn₁.le
      linarith only [hh,hs₂]
    linarith only [mul_le_mul_of_nonneg_left hh ht',show B ≤ b from h₃]
  have hnf : -(1+t) ≤ f z := by
    have hw : ‖T x‖ ≤ 1+9/8 := (T.le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hT)
    have hw' : ‖T (T x)‖ ≤ (1+9/8)^2 :=
      (T.le_opNorm _).trans (by rw [sq]; exact mul_le_mul hT hw (norm_nonneg _) (by norm_num))
    have h' := (abs_le.mp ((h.norming _ _).mp hw').2.1).1
    rw [ev,hf]
    nlinarith
  let r := (1-m)/(1+n)
  have hr : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hsr : (1+n)*r = 1-m := mul_div_cancel₀ _ (by linarith)
  let d := max 0 ((a-t*(a^2/(1-m))-L*r)/2)
  have hd : 0 ≤ d := le_max_left _ _
  have he : f z-(1+t) ≤ 2*d+(g z-(1+t))*r := by
    rw [ev f,hf]
    linarith only [mul_le_mul_of_nonneg_left hs₁ ht',mul_le_mul_of_nonneg_right hL₁ hr,
      (show (a-t*(a^2/(1-m))-L*r)/2 ≤ d from le_max_right _ _)]
  have hw : (1-g x)*r ≤ 1-f x := by rw [hn,hm]; linarith
  have hw' : (1+g x)*r ≤ 1+f x := by
    rw [hn,hm]
    apply le_of_mul_le_mul_left _ (show 0 < 1+n by linarith)
    rw [← mul_assoc,mul_comm (1+n),mul_assoc,hsr]
    linarith [neg_le_abs m]
  have hc := chord h.swap ht hx (by linarith : 0 ≤ 1+t) hz (by linarith)
    (by linarith) hnf hd hr he hw hw'
  rw [hg,hn,neg_sq,add_sub_cancel_left] at hc
  have hLB : L*B ≤ (1+t+d)*(1-n^2) :=
    (mul_le_mul hL₁ (show B ≤ b from h₃) hp.le (hL'.le.trans hL₁)).trans hc
  have hd' : d = (a-t*(a^2/(1-m))-L*r)/2 := by
    apply max_eq_right
    by_contra! h'
    have ee : d = 0 := max_eq_left h'.le
    rw [ee,add_zero] at hLB
    exact hL.not_ge hLB
  have hrf : r*(1-n^2) = (1-m)*(1-n) := by
    linarith only [congrArg (· * (1-n)) hsr]
  rw [hd'] at hLB
  change L*(B+(1-m)*(1-n)/2) ≤ _
  unfold left
  linarith only [hLB,congrArg (L * ·) hrf]

#print axioms compatibility
end Winter.Numerical.Pair
