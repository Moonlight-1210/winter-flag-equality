import WinterSimultaneous

/-! Fourteen stable sets of the 3-sun, with each incidence vector paired
with its bitwise complement. All optimizations below use real arithmetic. -/
noncomputable section
open scoped Classical
namespace Winter.Sun

abbrev Node := Fin 3 × Bool
abbrev Row := Node × Bool
abbrev Word := (Fin 3 → Bool) ⊕ (Fin 3 × Bool)

/-- The false nodes are the three clique vertices. A stable set chooses
only independent vertices, or one clique vertex and optionally its mate. -/
def bit : Word → Node → ℝ
  | .inl f,(i,b) => if b && f i then 1 else 0
  | .inr (j,c),(i,b) => if i = j ∧ (b = false ∨ c = true) then 1 else 0

def col (w : Word) (j : Row) : ℝ := if j.2 then bit w j.1 else 1 - bit w j.1

theorem binary (w : Word) (n : Node) : bit w n = 0 ∨ bit w n = 1 := by
  obtain ⟨i,b⟩ := n
  rcases w with f|⟨j,c⟩ <;> simp only [bit] <;> split <;> simp

theorem col_binary (w : Word) (j : Row) : col w j = 0 ∨ col w j = 1 := by
  rcases binary w j.1 with h|h <;> unfold col <;> split <;> simp [h]

def dist (w v : Word) := ∑ j : Row, |col w j - col v j|
def rad (w : Word) (c : Row → ℝ) := ∑ j : Row, |col w j - c j|

private theorem dist_sum (u v : Word) :
    dist u v = 2 * ((∑ i : Fin 3, |bit u (i,false) - bit v (i,false)|) +
      ∑ i : Fin 3, |bit u (i,true) - bit v (i,true)|) := by
  unfold dist
  rw [Fintype.sum_prod_type]
  have e (n : Node) : ∑ b : Bool, |col u (n,b)-col v (n,b)| =
      2*|bit u n-bit v n| := by
    simp only [Fintype.sum_bool,col,if_true,Bool.false_eq_true,if_false]
    rw [show 1-bit u n-(1-bit v n) = -(bit u n-bit v n) by ring,abs_neg]
    ring
  simp only [e,Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

private theorem bit_gap (u v : Word) (n : Node) : |bit u n-bit v n| ≤ 1 := by
  rcases binary u n with h|h <;> rcases binary v n with e|e <;> norm_num [h,e]

private theorem dist_null (f : Fin 3 → Bool) (v : Word) : dist (.inl f) v ≤ 8 := by
  have h (i : Fin 3) : bit (.inl f) (i,false) = 0 := by simp [bit]
  have he : (∑ i : Fin 3, |bit v (i,false)|) ≤ 1 := by
    rcases v with g|⟨j,c⟩
    · simp [bit]
    have e (i : Fin 3) : |bit (.inr (j,c)) (i,false)| =
        if i = j then (1:ℝ) else 0 := by simp [bit,apply_ite abs]
    simp [e]
  have hy : (∑ i : Fin 3, |bit (.inl f) (i,true)-bit v (i,true)|) ≤ 3 := by
    apply le_trans (Finset.sum_le_sum (fun i _ => bit_gap (.inl f) v (i,true)))
    norm_num
  rw [dist_sum]
  simp only [h,zero_sub,abs_neg]
  linarith

theorem dist_le (w v : Word) : dist w v ≤ 8 := by
  rcases w with f|⟨i,a⟩
  · exact dist_null f v
  rcases v with g|⟨j,b⟩
  · simpa only [dist,abs_sub_comm] using dist_null g (.inr (i,a))
  have aux (x : Fin 3) (c t : Bool) :
      ∑ i : Fin 3, |bit (.inr (x,c)) (i,t)| ≤ 1 := by
    refine le_trans (Finset.sum_le_sum (g := fun i => if i = x then (1:ℝ) else 0) ?_)
      (by simp)
    intro i _
    simp only [bit]
    split <;> split <;> norm_num
    grind
  have bd (t : Bool) : (∑ l : Fin 3, |bit (.inr (i,a)) (l,t) - bit (.inr (j,b)) (l,t)|) ≤ 2 := by
    refine le_trans (Finset.sum_le_sum (fun _ _ => abs_sub _ _)) ?_
    rw [Finset.sum_add_distrib]
    linarith [aux i a t,aux j b t]
  rw [dist_sum]
  linarith [bd false,bd true]

def allLeaves : Word := .inl (fun _ => true)
def singleCore : Word := .inr (0,false)
def paired (i : Fin 3) : Word := .inr (i,true)

theorem dist_eq : dist allLeaves singleCore = 8 := by
  rw [dist_sum]
  have e (i : Fin 3) : |bit allLeaves (i,false)-bit singleCore (i,false)| =
      if i = 0 then (1:ℝ) else 0 := by
    by_cases h : i = 0 <;> simp [allLeaves,singleCore,bit,h]
  have h (i : Fin 3) : |bit allLeaves (i,true)-bit singleCore (i,true)| = 1 := by
    simp [allLeaves,singleCore,bit]
  norm_num [e,h]

def center (j : Row) : ℝ :=
  let p : ℝ := if j.1.2 then 1/4 else 0
  if j.2 then p else 1-p

private theorem rad_sum (w : Word) :
    rad w center = 3/2 + (∑ i : Fin 3, 2*bit w (i,false)) +
      ∑ i : Fin 3, bit w (i,true) := by
  have e (i : Fin 3) :
      ∑ b : Bool, ∑ t : Bool, |col w ((i,b),t)-center ((i,b),t)| =
        1/2 + 2*bit w (i,false) + bit w (i,true) := by
    rcases binary w (i,false) with h|h <;> rcases binary w (i,true) with p|p <;>
      norm_num [Fintype.sum_bool,col,center,h,p]
  unfold rad
  simp only [Fintype.sum_prod_type,e,Finset.sum_add_distrib]
  norm_num

theorem rad_le (w : Word) : rad w center ≤ 9/2 := by
  rw [rad_sum]
  rcases w with f|⟨j,c⟩
  · have hy : (∑ i : Fin 3, bit (.inl f) (i,true)) ≤ 3 := by
      refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ)) ?_) (by norm_num)
      intro i _
      rcases binary (.inl f) (i,true) with h|h <;> simp [h]
    have hx (i : Fin 3) : bit (.inl f) (i,false) = 0 := by simp [bit]
    simp only [hx,mul_zero,Finset.sum_const_zero]
    linarith
  fin_cases j <;> cases c <;> norm_num [Fin.sum_univ_three,bit]

private theorem row_average (j : Row) (t : ℝ) :
    (if j.1.2 then (2:ℝ) else 1) ≤
      |col allLeaves j-t| + |col (paired 0) j-t| +
      |col (paired 1) j-t| + |col (paired 2) j-t| := by
  obtain ⟨⟨i,b⟩,c⟩ := j
  have h : (1:ℝ) ≤ |1-t| + |0-t| := by linarith [le_abs_self (1-t),neg_le_abs (0-t)]
  fin_cases i <;> cases b <;> cases c <;>
    norm_num [col,allLeaves,paired,bit,Fin.ext_iff] at h ⊢ <;>
    linarith [abs_nonneg t,abs_nonneg (1-t)]

theorem rad_lower (c : Row → ℝ) (a : ℝ) (h : ∀ w, rad w c ≤ a) : 9/2 ≤ a := by
  have he := Finset.sum_le_sum (s := Finset.univ) (fun j _ => row_average j (c j))
  have hl : ∑ j : Row, (if j.1.2 then (2:ℝ) else 1) = 18 := by
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool]
  rw [hl] at he
  simp only [Finset.sum_add_distrib] at he
  unfold rad at h
  linarith [h allLeaves,h (paired 0),h (paired 1),h (paired 2)]

#print axioms dist_le
#print axioms dist_eq
#print axioms rad_le
#print axioms rad_lower
end Winter.Sun
