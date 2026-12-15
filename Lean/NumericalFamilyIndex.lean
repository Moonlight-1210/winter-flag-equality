import NumericalFamilyLine
import NumericalExactFive

/-! Constancy of the full numerical index along the path. -/
noncomputable section
open Set WithLp MeasureTheory
namespace Winter.Numerical.Five.Family
set_option backward.isDefEq.respectTransparency false

variable {A t : ℝ}

theorem line_norm (hA : Range A) (ht : t ∈ Icc (0:ℝ) 1) (i) : ‖line A t i‖ ≤ A+1/100000 := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith [hA.valid.1])
  intro y hy
  have h₁ := (_root_.norm_fst_le y).trans_eq hy
  have h₂ := (_root_.norm_snd_le y).trans_eq hy
  have hw₁ : |weight i y.1| ≤ ‖y.1.snd.snd‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm y.1.snd.snd i
  have hw₂ := (weight_le i y.2).trans h₂
  have hsum : |y.1.fst| + |y.1.snd.fst| + ‖y.1.snd.snd‖ ≤ 1 :=
    (norm_pt _ _ _).symm.le.trans h₁
  obtain ⟨ha,hb,hb',_⟩ := ab hA ht i
  rw [Real.norm_eq_abs,line_apply]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    have ht := mul_le_mul_of_nonneg_left hsum hA.valid.pos.le
    rw [mul_one,mul_add,mul_add] at ht
    apply le_trans _ ht
    apply add_le_add
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_right (ha.trans (by linarith [hA.valid.1])) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hb' (abs_nonneg _))
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 100001/100000)]
    exact mul_le_mul hA.valid.1 hw₁ (abs_nonneg _) hA.valid.pos.le
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/100000)]
  exact mul_le_of_le_one_right (by norm_num) hw₂

def rotated (A : ℝ) : Y × Y →L[ℝ] Y × Y := ((Square.k A : ℝ)/exactK) • improved

theorem rotated_base (hA : Range A) (y : Y × Y) (hy : ‖y‖ ≤ 1) : ‖rotated A y‖ ≤ Square.k A := by
  rw [rotated,smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos hA.valid.kpos (by norm_num [exactK]))]
  exact (mul_le_mul_of_nonneg_left (improved_base y hy)
    (div_pos hA.valid.kpos (by norm_num [exactK])).le).trans_eq (div_mul_cancel₀ _ (by norm_num [exactK]))

theorem rotated_image (hA : Range A) (ht : t ∈ Icc (0:ℝ) 1) (y : Y × Y) (hy : ‖y‖ ≤ 1) (i) :
    |line A t i (rotated A y)| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact ((line A t i).le_opNorm _).trans
    ((mul_le_mul (line_norm hA ht _) (rotated_base hA y hy) (norm_nonneg _)
      (by linarith [hA.1])).trans_eq (mul_inv_cancel₀ (by linarith [hA.1])))

theorem rotated_apply (A t) (i) (y : Y × Y) :
    line A t i (rotated A y) = Square.k A *
      (b A t i * y.1.fst + signs i * y.1.snd.fst + 1/100000 * axis i * y.1.fst) := by
  rw [rotated,smul_apply,map_smul,smul_eq_mul,line_apply]
  change Square.k A/exactK * (a t i * 0 + b A t i * (exactK * y.1.fst) +
    100001/100000*(exactK*y.1.snd.fst*signs i) -
    1/100000*(exactK*y.1.snd.fst*signs i - exactK*y.1.fst*axis i)) = _
  unfold exactK
  ring

theorem rotated_zero (hA : Range A) (t) (y : Y × Y) : line A t 0 (rotated A y) = y.1.fst := by
  rw [rotated_apply,signs0,show b A t 0 = A from rfl,show axis 0 = 1 from rfl]
  unfold Square.k
  have ha : A+1/100000 ≠ 0 := by linarith [hA.1]
  rw [← div_eq_inv_mul,div_eq_iff ha]
  ring

theorem rotated_witness (hA : Range A) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ y : Y × Y, ‖y‖ ≤ 1 ∧ (∀ i, |line A t i y| ≤ 1) ∧ ∃ j, |line A t j (rotated A y)| = 1 := by
  let y := pt 1 0 0
  refine ⟨(y,y),?_,?_,0,?_⟩
  · rw [Prod.norm_def,max_self]
    norm_num [y,norm_pt]
  · intro i
    rw [line_apply]
    change |a t i * 1 + b A t i * 0 + 100001/100000 * 0 - 1/100000 * 0| ≤ 1
    simpa using (ab hA ht i).1.trans (show (389:ℝ)/500 ≤ 1 by norm_num)
  rw [rotated_zero hA]
  exact abs_one

theorem active_pair (ht : t ∈ Icc (0:ℝ) 1) {x z : ℝ} (h₁ : |x|+|z| ≤ 1)
    (h₂ : |x| + 30564/10000*|z| ≤ 2 + 1/50000)
    (h : |x|+|z|-1/50000 ≤ |C t*x+B t*z|) : |B t*x-z| ≤ 1 := by
  have hx := abs_le.mp (le_refl |x|)
  have hz := abs_le.mp (le_refl |z|)
  rw [abs_le]
  rcases le_abs.mp h with h|h
  · constructor
    · linarith [scalar_neg ht (x:=-x) (y:=z) (by linarith) (by linarith)]
    exact scalar_pos ht (by linarith) (by linarith)
  constructor
  · linarith [scalar_pos ht (x:=-x) (y:=-z) (by linarith) (by linarith)]
  linarith [scalar_neg ht (x:=x) (y:=-z) (by linarith) (by linarith)]

theorem abs_pair {u v r : ℝ} (h : |u+v| ≤ r) (k : |-u+v| ≤ r) :
    |u|+|v| ≤ r := by
  have hu := abs_le.mp h
  have hv := abs_le.mp k
  rcases le_total 0 u with hh|hh <;> rcases le_total 0 v with hk|hk
  all_goals
    first | rw [abs_of_nonneg hh] | rw [abs_of_nonpos hh]
    first | rw [abs_of_nonneg hk] | rw [abs_of_nonpos hk]
    linarith

theorem rotated_active (hA : Range A) (ht : t ∈ Icc (0:ℝ) 1) (i) (y : Y × Y) (hy : ‖y‖ ≤ 1)
    (hq : ∀ j, |line A t j y| ≤ 1) (he : |line A t i y| = 1) :
    |line A t i (rotated A y)| ≤ Square.k A := by
  let x := y.1.fst
  let z := y.1.snd.fst
  have h₁ : |x|+|z| ≤ 1 :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (Square.unit_budget y hy 0).1
  have err (j) : |line A t j y - (a t j*x+b A t j*z)| ≤ 1+1/50000-(|x|+|z|) := by
    obtain ⟨h₃,h₄⟩ := Square.unit_budget y hy j
    change |x|+|z|+_ ≤ 1 at h₃
    have h₅ := abs_le.mp (le_refl |weight j y.1|)
    have h₆ := abs_le.mp h₄
    rw [line_apply,abs_le]
    change -_ ≤ a t j*x + b A t j*z + _ - _ - _ ∧ a t j*x + b A t j*z + _ - _ - _ ≤ _
    constructor <;> linarith [abs_nonneg x,abs_nonneg z]
  have h₂ (j) : |a t j*x+b A t j*z| ≤ 2+1/50000-(|x|+|z|) := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (err j),abs_le.mp (hq j)]
  have h₀ : |x| + 30564/10000*|z| ≤ 2 + 1/50000 := by
    have h := h₂ 0
    rw [show a t 0 = 0 from rfl,show b A t 0 = A from rfl,zero_mul,zero_add,abs_mul,
      abs_of_pos hA.valid.pos] at h
    linarith [mul_le_mul_of_nonneg_right hA.1 (abs_nonneg z)]
  have hi : |x|+|z|-1/50000 ≤ |a t i*x+b A t i*z| := by
    have hh := abs_add_le (line A t i y - (a t i*x+b A t i*z)) (a t i*x+b A t i*z)
    rw [sub_add_cancel,he] at hh
    linarith [err i]
  by_cases hj : i = 0
  · subst i
    rw [rotated_zero hA]
    apply le_trans _ hA.valid.kmin
    apply scalar_zero ht (x:=|x|) (y:=|z|) (abs_nonneg _)
    · rw [show a t 0 = 0 from rfl,show b A t 0 = A from rfl,zero_mul,zero_add,abs_mul,
        abs_of_pos hA.valid.pos] at hi
      linarith [mul_le_mul_of_nonneg_right hA.2 (abs_nonneg z)]
    have hn := h₂ 2
    rw [show a t 2 = -C t from rfl,neg_mul] at hn
    have h := abs_pair (u:=C t*x) (v:=B t*z) (h₂ 1) hn
    rw [abs_mul,abs_mul,abs_of_pos (by linarith [(BC ht).1] : 0 < B t),
      abs_of_pos (by linarith [(BC ht).2.2.1] : 0 < C t)] at h
    linarith
  rw [rotated_apply,abs_mul,abs_of_pos hA.valid.kpos]
  apply mul_le_of_le_one_right hA.valid.kpos.le
  rw [show axis i = 0 from if_neg hj,mul_zero,zero_mul,add_zero]
  change |b A t i*x+signs i*z| ≤ 1
  rcases (show i=1∨i=2∨i=3∨i=4 by omega) with rfl|rfl|rfl|rfl
  · rw [signs1,neg_one_mul,← sub_eq_add_neg]
    exact active_pair ht h₁ h₀ hi
  · rw [signs2,one_mul,show b A t 2 = B t from rfl]
    rw [show a t 2 = -C t from rfl,neg_mul,← mul_neg] at hi
    have hp := active_pair ht (x:=-x) (z:=z) (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg])
    rw [mul_neg,← neg_add',abs_neg] at hp
    exact hp
  · rw [show b A t 3 = 0 from rfl,zero_mul,zero_add,signs3,neg_one_mul,abs_neg]
    linarith [abs_nonneg x]
  rw [show b A t 4 = 0 from rfl,zero_mul,zero_add,signs4,one_mul]
  linarith [abs_nonneg x]

theorem index_constant (hA : Range A) (ht : t ∈ Icc (0:ℝ) 1) : index (Space (line A t)) = Square.k A := by
  apply le_antisymm
  · exact MeanGraph.upper U D (line A t) (rotated A) (r:=Square.k A) hA.valid.kpos.le
      hA.valid.kle (rotated_base hA) (rotated_image hA ht) (rotated_active hA ht)
      (rotated_witness hA ht)
  exact MeanGraph.lower_of_rows U D (line A t) (A+1/100000) (by linarith [hA.1])
    (line_norm hA ht)

#print axioms index_constant
end Winter.Numerical.Five.Family
