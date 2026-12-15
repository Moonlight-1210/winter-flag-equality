import NumericalFamilyGap
import NumericalFamilyRealization

/-! A two-dimensional set of joint numerical indices for full affine spaces
with the same extension and retraction thresholds along nested exposed faces. -/
noncomputable section
open Set
namespace Winter.Numerical.Five.Family

theorem rank_range {A s : ℝ} (hA : Range A) (hl : Square.k A ≤ s) (hu : s ≤ 4863/10000) :
    ∃ t ∈ Icc (0:ℝ) 1, index (Space (line A t)) = Square.k A ∧
      rankOneIndex (Space (line A t)) = s := by
  have lo : rankOneIndex (Space (line A 0)) ≤ s := by
    rw [line_zero hA]
    exact (Square.exact_indices hA.valid).2.1.trans_le hl
  have hi := hu.trans (Gap.rankOne_last hA)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one (line_continuous A).continuousOn
    (show s ∈ Icc _ _ from ⟨lo,hi⟩)
  exact ⟨t,ht,index_constant hA ht,he⟩

theorem rank_profile {r s : ℝ} (hr : 100000/205701 ≤ r) (hr' : r ≤ 100000/205641)
    (hl : r ≤ s) (hu : s ≤ 4863/10000) :
    ∃ t ∈ Icc (0:ℝ) 1, Profile (line (Square.param r) t) r s := by
  obtain ⟨h,he⟩ := Square.inverse hr (hr'.trans (by norm_num))
  have hp : 0 < r := (by norm_num : (0:ℝ) < 100000/205701).trans_le hr
  have hA : Range (Square.param r) := by
    refine ⟨?_,h.2⟩
    rw [Square.param,le_sub_iff_add_le,← one_div,le_div_iff₀ hp]
    linarith
  obtain ⟨t,ht,hi,hs⟩ := rank_range hA (he.trans_le hl) hu
  exact ⟨t,ht,realization (line_good _ _) (hi.trans he) hs⟩

theorem interior_joint :
    (interior {z : ℝ × ℝ | ∃ q : Rows, Profile q z.1 z.2}).Nonempty := by
  let W : Set (ℝ × ℝ) :=
    Ioo (100000/205701) (100000/205641) ×ˢ Ioo (100000/205641) (4863/10000)
  have ho : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have h : W ⊆ {z : ℝ × ℝ | ∃ q : Rows, Profile q z.1 z.2} := by
    rintro ⟨r,s⟩ ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
    obtain ⟨t,_,ht⟩ := rank_profile ha.le hb.le (hb.trans hc).le hd.le
    exact ⟨_,ht⟩
  refine ⟨(4862/10000,48629/100000),interior_maximal h ho ?_⟩
  norm_num [W]

#print axioms rank_profile
#print axioms interior_joint
end Winter.Numerical.Five.Family
