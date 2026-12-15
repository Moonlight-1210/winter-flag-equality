import NumericalFourth
import NumericalPairBound

/-! A two-row model with numerical index at most 500000000000000 / 1058420125826621. -/
noncomputable section
open WithLp Set
namespace Winter.Numerical.PairExample
open SeqGraph Fourth

def rows (i : Fin 2) : Row :=
  if i = 0 then ⟨1391578088576267811/20000000000000000000,1058420125826621/500000000000000,
      -3406103469173173/10000000000000000,-10764737484503273/20000000000000000,1⟩
  else ⟨-32917819179536974497/50000000000000000000,18635400564453839/10000000000000000,
      2365376042574203/2000000000000000,-10764737484503273/20000000000000000,-1⟩

def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

def B : ℝ := 1058420125826621/500000000000000

theorem valid (i) : Valid (rows i) B := by
  fin_cases i <;> norm_num [rows,Valid,B,Bound,Fin.ext_iff]

theorem support (i) : ∃ a l, Support (rows i) (rows (other i)) (rows i).s a l := by
  fin_cases i
  · refine ⟨750224990174753447/625000000000000000,
      27272113577097459931/20000000000000000000,?_⟩
    norm_num [Support,Bound,rows,other,Fin.ext_iff]
  refine ⟨252760483430469237059/100000000000000000000,
    4327082332284246523/4000000000000000000,?_⟩
  norm_num [Support,Bound,rows,other,Fin.ext_iff]

abbrev X := SeqGraph (q rows)

def T : X →L[ℝ] X := transfer (q rows) (shift rows other B)

theorem radius_exact : ‖T‖ = 1 ∧ radius T = 500000000000000/1058420125826621 := by
  have h := operator rows other (B := B) (by norm_num [B]) valid ⟨0,rfl⟩ support
  unfold T
  exact ⟨h.1,h.2.trans (by norm_num [B])⟩

theorem two_rows :
    Nonempty (CompleteSpace X) ∧ Norming (R (q rows)) (Q (q rows)) ∧
    CubeApprox (Q (q rows)) ∧
    (∀ A : X →L[ℝ] X, ‖(R (q rows)).comp A‖ ≤ radius A) ∧
    1000000000000000/2116840251653243 ≤ index X ∧ index X ≤ 500000000000000/1058420125826621 := by
  have h := estimate rows other (B := B) (by norm_num [B]) valid ⟨0,rfl⟩ support
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,Pair.lower_index_pair h.2.1 h.2.2.1 h.2.2.2.1,
    h.2.2.2.2.2.trans_eq (by norm_num [B])⟩

theorem gap :
    (500000000000000/1058420125826621 : ℝ) - 1000000000000000/2116840251653243 <
      1/4000000000000000 := by norm_num

theorem nearly_sharp : radius T < index X + 1/4000000000000000 := by
  rw [radius_exact.2]
  linarith only [gap,two_rows.2.2.2.2.1]

#print axioms gap
#print axioms nearly_sharp
#print axioms support
#print axioms radius_exact
#print axioms two_rows
end Winter.Numerical.PairExample
