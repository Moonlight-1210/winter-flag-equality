import WinterColorGraph

/-! Deterministic rounding of a fractional coverage vector using
maximum weight stable sets and five colorings of induced subgraphs. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Winter.Coloring
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s : Finset V}
    {k : ℕ} {x w : V → ℝ}

private theorem sum_if (s : Finset V) (w : V → ℝ) :
    ∑ i, (if i ∈ s then w i else 0) = ∑ i ∈ s, w i := by
  rw [← sum_filter]
  simp

/-- Every feasible integral solution has a feasible incidence vector. -/
theorem Covered.feasible (hs : Covered G k s) (hk : 0 < k) :
    Feasible G k (fun i => if i ∈ s then 1 else 0) := by
  refine ⟨fun i => by by_cases h : i ∈ s <;> simp [h],?_⟩
  intro a ha
  obtain ⟨t,⟨C,hc,hst,he⟩,hv⟩ := hs.keep hk ha
  simp only [mul_ite,mul_one,mul_zero,sum_if,Nat.cast_one,one_mul] at hv ⊢
  by_cases h : C.Nonempty
  · obtain ⟨A,hA⟩ := h
    refine ⟨A,hst A hA,hv.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
      (fun i _ _ => ha i)) (Nat.cast_nonneg _))⟩
    intro i hi
    obtain ⟨B,hb,hi⟩ := he i hi
    rwa [show A = B from card_le_one.mp hc A hA B hb]
  have ht : t = ∅ := eq_empty_of_forall_notMem fun i hi => by
    obtain ⟨A,hA,_⟩ := he i hi
    exact h ⟨A,hA⟩
  exact ⟨∅,fun i hi => (notMem_empty _ hi).elim,by simpa [ht] using hv⟩

theorem Feasible.repeat_select (hx : Feasible G k x) (hk : 0 < k)
    (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    ∃ t : Finset V, Covered G n t ∧
      (∑ i, w i * (1-(1-x i/k)^n)) ≤ ∑ i ∈ t, w i := by
  induction n generalizing w with
  | zero =>
    exact ⟨∅,⟨∅,by simp,by simp,by simp⟩,by simp⟩
  | succ n ih =>
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hp : (0:ℝ) < k := by positivity
    let r (i) := 1-x i/k
    have hr (i) : 0 ≤ r i := sub_nonneg.mpr ((div_le_one hp).mpr ((hx.1 i).2.trans hk'))
    let a i := w i * (r i)^n
    obtain ⟨A,hA,ha⟩ := hx.2 a (fun i => mul_nonneg (hw i) (pow_nonneg (hr i) _))
    have ha' : (∑ i, a i * (x i/k)) ≤ ∑ i ∈ A, a i := by
      rw [show (∑ i, a i * (x i/k)) = (∑ i, a i*x i)/k by
        simp only [div_eq_mul_inv,Finset.sum_mul,mul_assoc]]
      exact (div_le_iff₀ hp).mpr (by rwa [mul_comm _ (k:ℝ)])
    let u i := if i ∈ A then 0 else w i
    obtain ⟨S,hS,hs⟩ := ih (w := u) (fun i => by unfold u; split; exact le_rfl; exact hw _)
    refine ⟨S ∪ A,hS.add hA,?_⟩
    have e : (∑ i ∈ S ∪ A, w i) = (∑ i ∈ S, u i) + ∑ i ∈ A, w i := by
      rw [← sum_if,← sum_if S,← sum_if A,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A <;> simp [u,hi]
    have f : (∑ i, w i*(1-(1-x i/k)^(n+1))) =
        (∑ i, u i*(1-(1-x i/k)^n)) + (∑ i ∈ A, w i) -
        (∑ i ∈ A, a i) + ∑ i, a i*(x i/k) := by
      rw [← sum_if A w,← sum_if A a,← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A <;> simp [u,hi,a,r,pow_succ] <;> ring
    rw [e,f]
    linarith only [hs,ha']

theorem Feasible.exponential (hx : Feasible G k x) (hk : 0 < k)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ t : Finset V, Covered G k t ∧
      (∑ i, w i * (1-exp (-x i))) ≤ ∑ i ∈ t, w i := by
  obtain ⟨t,ht,he⟩ := hx.repeat_select hk hw k
  refine ⟨t,ht,le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Real.one_sub_div_pow_le_exp_neg ((hx.1 i).2.trans ?_)) _) (hw i)) he⟩
  exact_mod_cast hk

theorem Feasible.round (hx : Feasible G k x) (hg : Perfect G) (hk : 0 < k)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ t : Finset V, Covered G k t ∧ (13/20:ℝ) * (∑ i, w i*x i) ≤ ∑ i ∈ t, w i := by
  obtain ⟨A,hA,ha⟩ := hx.exponential hk hw
  obtain ⟨B,hB,hb⟩ := hx.threshold hg hk hw (z := 10/15) (by norm_num) (by norm_num)
  obtain ⟨C,hC,hc⟩ := hx.threshold hg hk hw (z := 11/15) (by norm_num) (by norm_num)
  obtain ⟨D,hD,hd⟩ := hx.threshold hg hk hw (z := 12/15) (by norm_num) (by norm_num)
  obtain ⟨E,hE,he⟩ := hx.threshold hg hk hw (z := 13/15) (by norm_num) (by norm_num)
  obtain ⟨F,hF,hf⟩ := hx.threshold hg hk hw (z := 14/15) (by norm_num) (by norm_num)
  have hi := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (mix_bound (hx.1 i).1 (hx.1 i).2) (hw i)
  simp only [mul_add,mul_left_comm (w _),sum_add_distrib,← mul_sum] at hi
  by_contra! h
  linarith only [hi,ha,hb,hc,hd,he,hf,h A hA,h B hB,h C hC,h D hD,h E hE,h F hF]

#print axioms Covered.feasible
#print axioms Feasible.repeat_select
#print axioms Feasible.exponential
#print axioms Feasible.round
end Winter.Coloring
