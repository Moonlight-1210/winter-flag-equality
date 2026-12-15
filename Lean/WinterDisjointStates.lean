import WinterEquality

/-! Disjoint evaluations of facet slacks are separated by an effect on
every finite configuration. Partition a positive decomposition of the unit
according to the functional that vanishes on each summand. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S : Finset L}

theorem unit_decomposition (hr : A.Reached S) (hs : 1 < S.card) :
    ∃ w : Finset L → ℝ, (∀ F ∈ A.facets S, 0 < w F) ∧
      ∑ F ∈ A.facets S, w F • A.axis S F = A.unitVec S := by
  have pos {G} (hg : A.Reached G) (hn : G.Nonempty) : 0 < A.primal G :=
    content_pos A.primal_balance (fun _ _ h => (A.primal_point h).1) hg hn
  obtain ⟨R,hR⟩ := A.coordinates S
  have hn := Finset.card_pos.mp (Nat.zero_lt_one.trans hs)
  let b := (A.rankV S : ℝ) * A.primal S
  have hb : 0 < b := mul_pos (by exact_mod_cast A.rank_pos hn) (pos hr hn)
  let w := fun F => b⁻¹ * (A.primal F / A.jacAt S R hR F)
  refine ⟨w,?_,?_⟩
  · intro F hF
    have hf := mem_facets.mp hF
    exact mul_pos (inv_pos.mpr hb) (div_pos (pos (.step hr hf) hf.1.2.1) (jacAt_pos R hR F))
  apply Subtype.ext
  funext i
  rw [← at_mem i.property,← at_mem i.property,map_sum,A.at_unit i.property]
  have e (F) (hF : F ∈ A.facets S) : A.valAt S i (w F • A.axis S F) =
      b⁻¹ * (A.primal F / A.jacAt S R hR F * A.slack F S i) := by
    rw [map_smul,smul_eq_mul,at_axis (mem_facets.mp hF) i.property]
    exact mul_assoc b⁻¹ _ _
  rw [Finset.sum_congr rfl e,← Finset.mul_sum,A.primal_balance S hr hs R hR i i.property]
  exact inv_mul_cancel₀ hb.ne'

theorem separate_slacks (hr : A.Reached S) (hs : 1 < S.card)
    (p q : A.Space S →ₗ[ℝ] ℝ)
    (h : ∀ F, A.MaxFace F S → p (A.axis S F) = 0 ∨ q (A.axis S F) = 0) :
    ∃ u : A.Space S, (∀ i ∈ S, 0 ≤ A.valAt S i u ∧ A.valAt S i u ≤ 1) ∧
      p u = p (A.unitVec S) ∧ q u = 0 := by
  obtain ⟨w,hw,he⟩ := unit_decomposition hr hs
  let v := fun F => w F • A.axis S F
  let T := (A.facets S).filter fun F => q (A.axis S F) = 0
  have ht : T ⊆ A.facets S := Finset.filter_subset _ _
  let u := ∑ F ∈ T, v F
  let z := ∑ F ∈ A.facets S \ T, v F
  have e : z + u = A.unitVec S := (Finset.sum_sdiff ht).trans he
  have hn (i) (hi : i ∈ S) (F) (hf : F ∈ A.facets S) : 0 ≤ A.valAt S i (v F) := by
    rw [show v F = w F • A.axis S F from rfl,map_smul,smul_eq_mul]
    exact mul_nonneg (hw F hf).le (axis_nonneg (mem_facets.mp hf) hi)
  refine ⟨u,?_,?_,?_⟩
  · intro i hi
    have hz : 0 ≤ A.valAt S i z := by
      unfold z
      rw [map_sum]
      exact Finset.sum_nonneg fun F hF => hn i hi F (Finset.mem_sdiff.mp hF).1
    have ha := congrArg (A.valAt S i) e
    rw [map_add,A.at_unit hi] at ha
    refine ⟨?_,by linarith⟩
    unfold u
    rw [map_sum]
    exact Finset.sum_nonneg fun F hF => hn i hi F (ht hF)
  · have hz : p z = 0 := by
      unfold z
      rw [map_sum]
      refine Finset.sum_eq_zero ?_
      intro F hF
      obtain ⟨hf,hno⟩ := Finset.mem_sdiff.mp hF
      have hp := (h F (mem_facets.mp hf)).resolve_right fun hq =>
        hno (Finset.mem_filter.mpr ⟨hf,hq⟩)
      simp [v,hp]
    rw [← e,map_add,hz,zero_add]
  unfold u
  rw [map_sum]
  exact Finset.sum_eq_zero fun F hF => by simp [v,(Finset.mem_filter.mp hF).2]

/-- When there is only one label, the nonnegative cone has the unit as
its sole ray. No facet test is available in this case. -/
theorem separate_states (hr : A.Reached S) (p q : A.Space S →ₗ[ℝ] ℝ)
    (h : ∀ F, A.MaxFace F S → p (A.axis S F) = 0 ∨ q (A.axis S F) = 0)
    (h1 : S.card ≤ 1 → p (A.unitVec S) = 0 ∨ q (A.unitVec S) = 0) :
    ∃ u : A.Space S, (∀ i ∈ S, 0 ≤ A.valAt S i u ∧ A.valAt S i u ≤ 1) ∧
      p u = p (A.unitVec S) ∧ q u = 0 := by
  rcases le_or_gt S.card 1 with hs|hs
  · rcases h1 hs with hp|hq
    · exact ⟨0,by simp,by rw [map_zero,hp],map_zero _⟩
    exact ⟨A.unitVec S,fun _ hi => by rw [A.at_unit hi]; simp,rfl,hq⟩
  exact separate_slacks hr hs p q h

#print axioms unit_decomposition
#print axioms separate_slacks
#print axioms separate_states
end Winter.Cloud
