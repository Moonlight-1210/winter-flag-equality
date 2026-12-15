import WinterEquality
import Mathlib.Data.Nat.Choose.Sum

/-! Propagation of a positive flag defect from one face. Each saturated
chain above that face contributes, even if other branches have no loss. -/
noncomputable section
open scoped Classical
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {Q S : Finset L}

theorem Ex.restrict (h : A.Ex Q S) {F : Finset L} (hQ : Q ⊆ F) (hF : F ⊆ S) :
    A.Ex Q F := by
  obtain ⟨_,hn,u,hu,h0,h1⟩ := h
  exact ⟨hQ,hn,u,hu,h0,fun z hz => h1 z (hF hz)⟩

theorem Ex.rank_mono {S : Finset L} (h : A.Ex Q S) :
    A.rankV Q ≤ A.rankV S := by
  by_cases hs : S ⊆ Q
  · rw [Finset.Subset.antisymm hs h.1]
  obtain ⟨F,hf,hq⟩ := A.over h ⟨h.1,hs⟩
  rw [rank_facet hf]
  exact Nat.le_succ_of_le (Ex.rank_mono (h.restrict hq hf.1.1))
termination_by S.card
decreasing_by exact Finset.card_lt_card hf.2.1

theorem Ex.rank_strict (h : A.Ex Q S) (hs : ¬ S ⊆ Q) :
    A.rankV Q < A.rankV S := by
  obtain ⟨F,hf,hq⟩ := A.over h ⟨h.1,hs⟩
  rw [rank_facet hf]
  exact Nat.lt_succ_of_le (h.restrict hq hf.1.1).rank_mono

theorem Calibrated.sum_defect {W : Finset L → ℝ} (H : A.Calibrated W)
    (hr : A.Reached S) (hs : 1 < S.card) :
    ∑ F ∈ A.facets S, ((A.flags F : ℝ) - W F) ≤ A.flags S - W S := by
  rw [Finset.sum_sub_distrib,A.flag_rec hs]
  exact sub_le_sub_left (H.local_step hr hs).1 _

theorem Calibrated.propagate_aux {W : Finset L → ℝ} (H : A.Calibrated W)
    (hc : ∀ {T : Finset L}, A.Reached T → A.Ex Q T → ¬ T ⊆ Q →
      A.rankV T - A.rankV Q ≤ ((A.facets T).filter fun F => Q ⊆ F).card)
    {S : Finset L} (hr : A.Reached S) (h : A.Ex Q S) :
    (Nat.factorial (A.rankV S - A.rankV Q) : ℝ) * ((A.flags Q : ℝ) - W Q) ≤
      A.flags S - W S := by
  by_cases hs : S ⊆ Q
  · rw [Finset.Subset.antisymm hs h.1]
    simp
  let M := (A.facets S).filter fun F => Q ⊆ F
  let m := A.rankV S - A.rankV Q
  let d := (A.flags Q : ℝ) - W Q
  have hm : 0 < m := Nat.sub_pos_of_lt (h.rank_strict hs)
  have hd : 0 ≤ d := sub_nonneg.mpr (H.bound (reached_of_ex hr h))
  have hsize : 1 < S.card := lt_of_le_of_lt (Finset.card_pos.mpr h.2.1)
    (Finset.card_lt_card (show Q ⊂ S from ⟨h.1,hs⟩))
  have hfac : m.factorial = m * (m-1).factorial := by
    exact (by simpa only [Nat.sub_add_cancel hm] using Nat.factorial_succ (m-1))
  change (m.factorial : ℝ) * d ≤ _
  rw [hfac,Nat.cast_mul,mul_assoc]
  calc
    _ ≤ (M.card : ℝ) * ((Nat.factorial (m-1) : ℝ) * d) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc hr h hs) (by positivity)
    _ = ∑ _F ∈ M, ((Nat.factorial (m-1) : ℝ) * d) := by simp
    _ ≤ ∑ F ∈ M, ((A.flags F : ℝ) - W F) := by
      apply Finset.sum_le_sum
      intro F hF
      obtain ⟨hf,hq⟩ := Finset.mem_filter.mp hF
      have hmax := mem_facets.mp hf
      have he : m - 1 = A.rankV F - A.rankV Q := by
        unfold m
        rw [rank_facet hmax]
        omega
      rw [he]
      exact Calibrated.propagate_aux H hc (.step hr hmax) (h.restrict hq hmax.1.1)
    _ ≤ ∑ F ∈ A.facets S, ((A.flags F : ℝ) - W F) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ hf _ => sub_nonneg.mpr (H.bound (.step hr (mem_facets.mp hf))))
    _ ≤ _ := H.sum_defect hr hsize
termination_by S.card
decreasing_by exact Finset.card_lt_card hmax.2.1

theorem binomial_loss {n d : ℕ} (h : d ≤ n) :
    (n.factorial : ℝ) / 3^n ≤ ((n-d).factorial : ℝ) *
      ((1/2:ℝ)^d * (d.factorial : ℝ)) := by
  have hb : (2:ℝ)^d * n.choose d ≤ 3^n := by
    have hsum := Finset.single_le_sum (s := Finset.range (n+1))
      (f := fun i => (2:ℝ)^i * 1^(n-i) * n.choose i) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    rw [← add_pow] at hsum
    norm_num at hsum
    exact hsum
  rw [← Nat.choose_mul_factorial_mul_factorial h,Nat.cast_mul,Nat.cast_mul,div_pow,one_pow]
  field_simp
  have hc := mul_le_mul_of_nonneg_right hb (show 0 ≤ (d.factorial:ℝ) * (n-d).factorial by positivity)
  linarith

#print axioms Ex.rank_mono
#print axioms Calibrated.propagate_aux
#print axioms binomial_loss
end Winter.Cloud
