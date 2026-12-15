import WinterSunHull

/-! Supporting rows for the 3-sun realization. -/
noncomputable section
open scoped Classical
namespace Winter.Sun

def pos (u : E → ℝ) (n : Node) := u (atom (n,true))
def neg (u : E → ℝ) (n : Node) := u (atom (n,false))

def Witness (u : E → ℝ) : Prop :=
  ∃ v ∈ A.V, (∀ x ∈ S, v x = 0 ∨ v x = 1) ∧
    (∃ x ∈ S, v x = 1) ∧ ∀ x ∈ S, v x = 1 → 0 < u x

theorem top_values {u : E → ℝ} (hu : u ∈ A.V) :
    ∃ b : ℝ, ∀ w, u (col w) = b + ∑ n : Node, (pos u n - neg u n) * bit w n := by
  obtain ⟨t,he⟩ := eval_col hu
  refine ⟨t + ∑ n, neg u n,fun w => ?_⟩
  rw [he,Fintype.sum_prod_type,add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp [col,pos,neg]
  ring

theorem erase_bit {w : Word} {n : Node} (h : bit w n = 1) :
    ∃ v : Word, ∀ j : Node, bit v j = bit w j - if j = n then 1 else 0 := by
  obtain ⟨i,b⟩ := n
  rcases w with f|⟨a,c⟩
  · have e : b = true ∧ f i = true := by simpa [bit] using h
    obtain ⟨rfl,hi⟩ := e
    refine ⟨.inl (fun j => if j=i then false else f j),?_⟩
    rintro ⟨j,t⟩
    by_cases hj : j=i <;> cases t <;> simp [bit,hj,hi]
  have e : i=a ∧ (b=false ∨ c=true) := by cases b <;> simpa [bit] using h
  obtain ⟨rfl,ht⟩ := e
  cases b
  · refine ⟨.inl (fun j => if j=i then c else false),?_⟩
    rintro ⟨j,t⟩
    by_cases hj : j=i <;> cases t <;> simp [bit,hj]
  have hc : c = true := by simpa using ht
  subst c
  refine ⟨.inr (i,false),?_⟩
  rintro ⟨j,t⟩
  by_cases hj : j=i <;> cases t <;> simp [bit,hj]

theorem positive_row {u : E → ℝ} (hu : u ∈ A.V) (hp : ∀ x ∈ S, 0 ≤ u x)
    {n : Node} (hn : 0 < pos u n) : Witness u := by
  by_cases g : 0 < neg u n
  · let v := coord (n,true) + coord (n,false) - height
    have hv : v ∈ A.V := A.V.sub_mem (A.V.add_mem (mem_coord _) (mem_coord _)) height_mem
    have e (i : Node) (b : Bool) : v (atom (i,b)) = if i=n then 1 else 0 := by
      by_cases hi : i=n <;> cases b <;> simp [v,coord,atom,hi,height]
    have e' (w) : v (col w) = 0 := by
      change col w (n,true) + col w (n,false) - height (col w) = _
      rw [height_col]
      simp [col]
    refine ⟨v,hv,?_,⟨_,base_sub (atom_mem (n,true)),by simp [e]⟩,?_⟩
    · intro x hx
      rcases cases_S hx with ⟨⟨i,b⟩,rfl⟩|⟨w,rfl⟩
      · rw [e]; split <;> simp
      exact Or.inl (e' w)
    intro x hx h
    rcases cases_S hx with ⟨⟨i,b⟩,rfl⟩|⟨w,rfl⟩
    · have eq : i=n := by simpa [e] using h
      subst i
      cases b
      · exact g
      exact hn
    simp [e'] at h
  refine ⟨coord (n,true),mem_coord _,fun _ hx => binary_S hx _,
    ⟨_,base_sub (atom_mem (n,true)),by simp [coord,atom]⟩,?_⟩
  intro x hx h
  rcases cases_S hx with ⟨i,rfl⟩|⟨w,rfl⟩
  · have eq : i = (n,true) := by simpa [coord,atom] using h
    subst i
    exact hn
  have eq : bit w n = 1 := h
  obtain ⟨v,hv⟩ := erase_bit eq
  obtain ⟨b,hb⟩ := top_values hu
  have e := hp _ (col_mem v)
  rw [hb] at e
  simp only [hv,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at e
  rw [hb]
  linarith

def weight (d : Node → ℝ) (w : Word) := ∑ n : Node, d n * bit w n

theorem weight_inl (d : Node → ℝ) (f : Fin 3 → Bool) :
    weight d (.inl f) = ∑ i, if f i then d (i,true) else 0 := by
  rw [weight,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  cases e : f i <;> simp [bit,e]

theorem weight_inr (d : Node → ℝ) (i : Fin 3) (c : Bool) :
    weight d (.inr (i,c)) = d (i,false) + if c then d (i,true) else 0 := by
  rw [weight,Fintype.sum_prod_type,Finset.sum_eq_single i]
  · cases c <;> simp [bit,add_comm]
  · intro j _ h
    simp [bit,h]
  simp

theorem clique_row {u : E → ℝ} {q : Node → ℝ}
    (hb : ∀ n, q n = 0 ∨ q n = 1) (hh : ∃ n, q n = 1)
    (hs : ∀ n, q n = 1 → 0 < neg u n)
    (hw : ∀ w, weight q w = 0 ∨ weight q w = 1)
    (he : ∀ w, weight q w = 0 → 0 < u (col w)) : Witness u := by
  let f : Row → ℝ := fun j => if j.2 then 0 else q j.1
  let v := lin f + (1 - ∑ n, q n) • height
  have hv : v ∈ A.V := A.V.add_mem (lin_mem f) (A.V.smul_mem _ height_mem)
  have e (j) : v (atom j) = f j := by simp [v]
  have e' (w) : v (col w) = 1 - weight q w := by
    simp only [v,lin,Pi.add_apply,Pi.smul_apply,smul_eq_mul,height_col,mul_one,
      Finset.sum_apply,coord]
    rw [Fintype.sum_prod_type]
    have h (n) : (∑ b : Bool, f (n,b) * col w (n,b)) = q n - q n * bit w n := by
      simp [f,col,mul_sub]
    simp only [h,Finset.sum_sub_distrib,weight]
    ring
  obtain ⟨n,hn⟩ := hh
  refine ⟨v,hv,?_,⟨_,base_sub (atom_mem (n,false)),by simp [e,f,hn]⟩,?_⟩
  · intro x hx
    rcases cases_S hx with ⟨⟨i,b⟩,rfl⟩|⟨w,rfl⟩
    · cases b <;> simp [e,f,hb]
    rcases hw w with h|h <;> simp [e',h]
  intro x hx h
  rcases cases_S hx with ⟨⟨i,b⟩,rfl⟩|⟨w,rfl⟩
  · cases b
    · exact hs i (by simpa [e,f] using h)
    simp [e,f] at h
  rw [e'] at h
  exact he w (by linarith)

#print axioms positive_row
#print axioms clique_row
end Winter.Sun
