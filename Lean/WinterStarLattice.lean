import WinterStarIndex

/-! Integer decomposition with a simultaneous balance constraint on every
block. A lattice point means an affine function whose values on the given
labels are integers. No coordinates on the ambient space are needed. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud.StarData
variable {L : Type*} {A : Cloud L} {S F : Finset L} {u : Func L} {x : L}
variable (D : StarData A S F)

def IntegralData (S : Finset L) (u : Func L) (n : ℕ) : Prop :=
  ∀ i ∈ S, ∃ m : ℕ, m ≤ n ∧ u i = m

private theorem block_integer {n : ℕ} (h : IntegralData S u n) (x : L) :
    ∃ m : ℕ, ∑ i ∈ D.block x, u i = (m : ℝ) := by
  refine ⟨∑ i ∈ D.block x, ⌊u i⌋₊,?_⟩
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨m,_,e⟩ := h _ (Finset.mem_filter.mp hi).1
  rw [e,Nat.floor_natCast]

private theorem balance_step {n q r : ℕ} {t : ℝ} (ht : ∃ m : ℕ, t = m)
    (hl : (↑n+1:ℝ) * q ≤ t) (hh : t ≤ (↑n+1:ℝ) * r) :
    let k : ℝ := ⌊t / (↑n+1:ℝ)⌋₊
    (q : ℝ) ≤ k ∧ k ≤ (r : ℝ) ∧ (n : ℝ) * q ≤ t-k ∧ t-k ≤ (n : ℝ) * r := by
  obtain ⟨m,rfl⟩ := ht
  let d : ℝ := ↑n + 1
  let k := ⌊(m : ℝ) / d⌋₊
  have hd : 0 < d := by unfold d; positivity
  have hlo : (q : ℝ) ≤ (m : ℝ) / d := (le_div_iff₀' hd).mpr hl
  have hup : (m : ℝ) / d ≤ (r : ℝ) := (div_le_iff₀' hd).mpr hh
  have hle : k ≤ r := (Nat.floor_mono hup).trans_eq (Nat.floor_natCast r)
  have hq : (q : ℝ) ≤ k := by exact_mod_cast Nat.le_floor hlo
  have hk : (k : ℝ) ≤ (m : ℝ) / d := Nat.floor_le (by positivity)
  have hk' : (m : ℝ) / d < (k : ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨hq,Nat.cast_le.mpr hle,?_,?_⟩
  · have e := (le_div_iff₀' hd).mp hk
    change (n : ℝ) * q ≤ m - (k : ℝ)
    unfold d at e
    nlinarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hlt : (m : ℝ) < ↑n * (r : ℝ) + ↑k + 1 := by
    have e := mul_div_cancel₀ (m : ℝ) hd.ne'
    have h := mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    change ((n : ℝ) + 1) * ((m : ℝ) / d) = _ at e
    linarith
  have hi : m < n*r + k + 1 := by exact_mod_cast hlt
  apply sub_le_iff_le_add.mpr
  change (m : ℝ) ≤ ↑n * (r : ℝ) + ↑k
  exact_mod_cast Nat.le_of_lt_succ hi

private theorem integral_step {n : ℕ} (hv : u ∈ A.V) (h : IntegralData S u (n+1)) :
    ∃ v ∈ A.V, (∀ i ∈ S, v i = 0 ∨ v i = 1) ∧ IntegralData S (u-v) n ∧
      ∀ x ∈ S \ F, ∑ i ∈ D.block x, v i =
        (⌊(∑ i ∈ D.block x, u i) / (↑n+1:ℝ)⌋₊ : ℝ) := by
  let d : ℝ := ↑n+1
  have hd : 0 < d := by unfold d; positivity
  let f := d⁻¹ • u
  have hf : Effect S f := by
    intro i hi
    obtain ⟨m,hm,e⟩ := h i hi
    have le : (m : ℝ) ≤ d := by unfold d; exact_mod_cast hm
    rw [show f i = (m : ℝ) / d by simp [f,e,div_eq_inv_mul]]
    exact ⟨by positivity,(div_le_one hd).mpr le⟩
  obtain ⟨v,hm,hb,hp,hs⟩ := D.round (u := f) (A.V.smul_mem _ hv) hf
  refine ⟨v,hm,hb,?_,?_⟩
  · intro i hi
    obtain ⟨m,hmi,e⟩ := h i hi
    rw [Pi.sub_apply,e]
    rcases hb i hi with h0|h1
    · refine ⟨m,?_,by rw [h0,sub_zero]⟩
      by_contra hn
      have he : f i = 1 := by
        have em : u i = d := by rw [e]; unfold d; exact_mod_cast (show m = n+1 by omega)
        simp [f,em,inv_mul_cancel₀ hd.ne']
      exact zero_ne_one (h0.symm.trans ((hp i ⟨hi,.inr he⟩).trans he))
    have hn : 1 ≤ m := by
      by_contra hh
      have he : f i = 0 := by simp [f,e,show m = 0 by omega]
      exact one_ne_zero (h1.symm.trans ((hp i ⟨hi,.inl he⟩).trans he))
    exact ⟨m-1,by omega,by rw [h1,Nat.cast_sub hn,Nat.cast_one]⟩
  intro x hx
  rw [hs x hx]
  simp only [f,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,d,div_eq_inv_mul]

theorem split_integral {n q r : ℕ} (hx : x ∈ S \ F) (hv : u ∈ A.V) (h : IntegralData S u n)
    (hl : (n : ℝ) * q ≤ ∑ i ∈ D.block x, u i) (hh : ∑ i ∈ D.block x, u i ≤ (n : ℝ) * r) :
    ∃ v : Fin n → Func L, (∀ j, v j ∈ A.V) ∧
      (∀ j, ∀ i ∈ S, v j i = 0 ∨ v j i = 1) ∧
      (∀ i ∈ S, ∑ j, v j i = u i) ∧
      ∀ j, ∀ y ∈ S \ F, (q : ℝ) ≤ ∑ i ∈ D.block y, v j i ∧
        ∑ i ∈ D.block y, v j i ≤ (r : ℝ) := by
  induction n generalizing u with
  | zero =>
    refine ⟨Fin.elim0,fun j => j.elim0,fun j => j.elim0,?_,fun j => j.elim0⟩
    intro i hi
    obtain ⟨m,hm,e⟩ := h i hi
    simp [e,show m = 0 by omega]
  | succ n ih =>
    rw [Nat.cast_succ] at hl hh
    obtain ⟨v,hm,hb,hs,ev⟩ := D.integral_step hv h
    obtain ⟨hq,hr,h1,h2⟩ := balance_step (D.block_integer h x) hl hh
    have e : ∑ i ∈ D.block x, (u-v) i = (∑ i ∈ D.block x, u i) -
        (⌊(∑ i ∈ D.block x, u i) / (↑n+1:ℝ)⌋₊ : ℝ) := by
      simp only [Pi.sub_apply,Finset.sum_sub_distrib,ev x hx]
    obtain ⟨w,hw,bw,ew,sw⟩ := ih (A.V.sub_mem hv hm) hs (h1.trans_eq e.symm)
      (e.trans_le h2)
    refine ⟨Fin.cons v w,?_,?_,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hm
      | succ k => exact hw k
    · intro j
      cases j using Fin.cases with
      | zero => exact hb
      | succ k => exact bw k
    · intro i hi
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,ew i hi,Pi.sub_apply,
        add_sub_cancel]
    intro j y hy
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero,D.same_sum hy hx hm,ev x hx]
      exact ⟨hq,hr⟩
    | succ k => exact sw k y hy

theorem balanced {n : ℕ} (hn : 0 < n) (hx : x ∈ S \ F)
    (hv : u ∈ A.V) (h : IntegralData S u n) :
    let μ := (∑ i ∈ D.block x, u i) / n
    ∃ v : Fin n → Func L, (∀ j, v j ∈ A.V) ∧
      (∀ j, ∀ i ∈ S, v j i = 0 ∨ v j i = 1) ∧
      (∀ i ∈ S, ∑ j, v j i = u i) ∧
      ∀ j, ∀ y ∈ S \ F, (⌊μ⌋₊ : ℝ) ≤ ∑ i ∈ D.block y, v j i ∧
        ∑ i ∈ D.block y, v j i ≤ (⌈μ⌉₊ : ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 0 ≤ ∑ i ∈ D.block x, u i := by
    obtain ⟨m,e⟩ := D.block_integer h x
    rw [e]
    positivity
  exact D.split_integral hx hv h ((le_div_iff₀' hp).mp (Nat.floor_le (div_nonneg ht hp.le)))
    ((div_le_iff₀' hp).mp (Nat.le_ceil _))

#print axioms balanced
end Winter.Cloud.StarData
