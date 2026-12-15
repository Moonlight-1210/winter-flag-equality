import NumericalFourth

/-! A two-row model with numerical index at most 2000000 / 4233679. -/
noncomputable section
open WithLp Set
namespace Winter.Numerical.TwoRows
open SeqGraph Fourth

def rows (i : Fin 2) : Row :=
  if i = 0 then ⟨7/100,4233679/2000000,-3412157/10000000,-53871/100000,1⟩
  else ⟨-65819/100000,186371835/100000000,11825267/10000000,-53871/100000,-1⟩

def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

def B : ℝ := 4233679/2000000

theorem valid (i) : Valid (rows i) B := by
  fin_cases i <;> norm_num [rows,Valid,B,Bound,Fin.ext_iff]

theorem support (i) : ∃ a l, Support (rows i) (rows (other i)) (rows i).s a l := by
  fin_cases i
  · refine ⟨120090272/100000000,136322386/100000000,?_⟩
    norm_num [Support,Bound,rows,other,Fin.ext_iff]
  refine ⟨25268961/10000000,108173271/100000000,?_⟩
  norm_num [Support,Bound,rows,other,Fin.ext_iff]

abbrev X := SeqGraph (q rows)

def T : X →L[ℝ] X := transfer (q rows) (shift rows other B)

theorem radius_exact : ‖T‖ = 1 ∧ radius T = 2000000/4233679 := by
  have h := operator rows other (B := B) (by norm_num [B]) valid ⟨0,rfl⟩ support
  unfold T
  exact ⟨h.1,h.2.trans (by norm_num [B])⟩

theorem two_rows :
    Nonempty (CompleteSpace X) ∧ Norming (R (q rows)) (Q (q rows)) ∧
    CubeApprox (Q (q rows)) ∧
    (∀ A : X →L[ℝ] X, ‖(R (q rows)).comp A‖ ≤ radius A) ∧
    25000/53021 ≤ index X ∧ index X ≤ 2000000/4233679 := by
  have h := estimate rows other (B := B) (by norm_num [B]) valid ⟨0,rfl⟩ support
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
    h.2.2.2.2.2.trans_eq (by norm_num [B])⟩

#print axioms support
#print axioms radius_exact
#print axioms two_rows
end Winter.Numerical.TwoRows
