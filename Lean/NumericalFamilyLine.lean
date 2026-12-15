import NumericalFiveFamily
import NumericalRankContinuity

/-! An affine path keeping the zeroth row fixed. The two moving
rows satisfy uniform inequalities on their active faces. -/
noncomputable section
open Set WithLp MeasureTheory
namespace Winter.Numerical.Five.Family
set_option backward.isDefEq.respectTransparency false

def B (t : ℝ) := 147/100 + 26/100*t
def C (t : ℝ) := 389/500 - 29/500*t
def a (t : ℝ) (i : Fin 5) : ℝ :=
  if i = 1 then C t else if i = 2 then -(C t) else 0
def b (A t : ℝ) (i : Fin 5) : ℝ :=
  if i = 0 then A else if i = 1 ∨ i = 2 then B t else 0

def line (A t : ℝ) (i : Fin 5) : StrongDual ℝ (Y × Y) :=
  { toFun := fun y => a t i * y.1.fst + b A t i * y.1.snd.fst +
      (100001/100000 * y.1.snd.snd i) - (1/100000 * y.2.snd.snd i)
    map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,add_fst,add_snd,Pi.add_apply]; ring
    map_smul' := by
      intro c x
      simp only [Prod.smul_fst,Prod.smul_snd,smul_fst,smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      ring
    cont := by fun_prop }

theorem line_apply (A t : ℝ) (i) (y : Y × Y) :
    line A t i y = a t i * y.1.fst + b A t i * y.1.snd.fst +
      (100001/100000 * weight i y.1) - (1/100000 * weight i y.2) := rfl

theorem line_good (A t : ℝ) : Good (line A t) := by
  constructor
  · intro v w i
    change a t i * 0 + b A t i * 0 + 100001/100000*v i - 1/100000*w i = _
    ring
  intro i hi y
  rw [line_apply]
  rcases hi with rfl|rfl <;> norm_num [a,b,Fin.ext_iff]

def Range (A : ℝ) : Prop := 20564/10000 ≤ A ∧ A ≤ 2057/1000

variable {A : ℝ}

theorem Range.valid (h : Range A) : Square.Valid A :=
  ⟨by linarith [h.1],h.2⟩

theorem line_zero (h : Range A) : line A 0 = Square.obs A := by
  funext i
  apply ContinuousLinearMap.ext
  intro y
  rw [line_apply,Square.obs_apply]
  unfold a b C B Square.rate Square.slope Square.B
  rw [min_eq_right (show 147/100 ≤ A by linarith [h.1])]
  norm_num

theorem line_continuous (A : ℝ) : Continuous (fun t : ℝ => rankOneIndex (Space (line A t))) := by
  have he : line A = fun t i => line A 0 i + t • (line A 1 i - line A 0 i) := by
    funext t i
    apply ContinuousLinearMap.ext
    intro y
    change line A t i y = line A 0 i y + t * (line A 1 i y - line A 0 i y)
    simp only [line_apply,a,b,C,B]
    split_ifs <;> ring
  unfold Space
  rw [he]
  exact MeanGraph.affine_rank_path U D (line A 0) (fun i => line A 1 i - line A 0 i)

variable {t : ℝ}

theorem BC (ht : t ∈ Icc (0:ℝ) 1) :
    147/100 ≤ B t ∧ B t ≤ 173/100 ∧ 72/100 ≤ C t ∧ C t ≤ 389/500 := by
  unfold B C
  constructor
  · linarith [ht.1]
  exact ⟨by linarith [ht.2],by linarith [ht.2],by linarith [ht.1]⟩

theorem ab (h : Range A) (ht : t ∈ Icc (0:ℝ) 1) (i) :
    |a t i| ≤ 389/500 ∧ 0 ≤ b A t i ∧ b A t i ≤ A ∧
      (i ≠ 0 → b A t i ≤ 173/100) := by
  have hh := h.1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := BC ht
  rcases (show i=0∨i=1∨i=2∨i=3∨i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [a,b,Fin.ext_iff,abs_le] <;> repeat' first | constructor | linarith [h.1]

theorem scalar_zero (ht : t ∈ Icc (0:ℝ) 1) {x y : ℝ} (hx : 0 ≤ x)
    (h : x - 1057/1000*y ≤ 1/50000)
    (hh : (1+C t)*x + (1+B t)*y ≤ 2+1/50000) :
    x ≤ 100000/205701 := by
  have hb : 0 ≤ 1+B t := by linarith [(BC ht).1]
  have hk := mul_le_mul_of_nonneg_left h hb
  unfold B C at *
  linarith [mul_nonneg ht.1 hx,ht.2]

theorem scalar_pos (ht : t ∈ Icc (0:ℝ) 1) {x y : ℝ}
    (h : (1-C t)*x - (B t-1)*y ≤ 1/50000) (hh : x+y ≤ 1) :
    B t*x-y ≤ 1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := BC ht
  have hp : 0 < B t-C t := by linarith
  have hn : 0 ≤ B t*(B t-1) - (1-C t) := by
    linarith [mul_nonneg (by linarith : 0 ≤ B t) (by linarith : 0 ≤ B t-147/100)]
  apply (mul_le_mul_iff_right₀ hp).mp
  have hq := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ B t + 1)
  have hr := mul_le_mul_of_nonneg_left hh hn
  unfold B C at *
  linarith only [hq,hr,mul_nonneg ht.1 (sub_nonneg.mpr ht.2),ht.1,ht.2]

theorem scalar_neg (ht : t ∈ Icc (0:ℝ) 1) {x y : ℝ}
    (h : (1+C t)*x - (B t-1)*y ≤ 1/50000) (hh : x+30564/10000*y ≤ 2+1/50000) :
    B t*x+y ≤ 1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := BC ht
  have hp : 0 < 30564/10000*(1+C t)+(B t-1) := by linarith
  have hn : 0 ≤ B t*(B t-1) + (1+C t) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  apply (mul_le_mul_iff_right₀ hp).mp
  have hq := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 30564/10000*B t - 1)
  have hr := mul_le_mul_of_nonneg_left hh hn
  unfold B C at *
  linarith only [hq,hr,mul_nonneg ht.1 (sub_nonneg.mpr ht.2),ht.1,ht.2]

#print axioms line_good
#print axioms line_continuous
#print axioms scalar_zero
#print axioms scalar_pos
#print axioms scalar_neg
end Winter.Numerical.Five.Family
