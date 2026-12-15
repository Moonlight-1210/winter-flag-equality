import WinterFlagLower
import WinterPropagation
import WinterForbidden

/-! Factorial multiplicity of a defect, with all incidence counts
proved for finite hulls. Ranks in a cloud are dimensions plus one. -/
noncomputable section
open scoped Classical
open Module Set
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {W : Finset L → ℝ} {Q S F : Finset L}

theorem Calibrated.propagate (H : A.Calibrated W) (hr : A.Reached S) (h : A.Ex Q S) :
    (Nat.factorial (A.rankV S - A.rankV Q) : ℝ) * ((A.flags Q : ℝ) - W Q) ≤
      A.flags S - W S :=
  H.propagate_aux (fun _ h' _ => h'.facets_above) hr h

/-- A local loss detected at one adjacent pair of faces propagates
to every higher face with the multiplicity of saturated chains. -/
theorem Calibrated.chain_loss (H : A.Calibrated W) (hr : A.Reached S) (h : A.Ex Q S)
    (hf : A.MaxFace F Q)
    (hl : (1/2 : ℝ) ^ A.rankV F * A.flags F ≤ (A.flags Q : ℝ) - W Q) :
    ((A.rankV S - A.rankV Q).factorial : ℝ) *
      ((1/2 : ℝ) ^ A.rankV F * (A.rankV F).factorial) ≤ (A.flags S : ℝ) - W S := by
  refine le_trans ?_ (H.propagate hr h)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ hl
  have hb := flags_lower (.step (reached_of_ex hr h) hf) hf.1.2.1
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity)

theorem Calibrated.dimension_loss (H : A.Calibrated W) (hr : A.Reached S) (h : A.Ex Q S)
    (hf : A.MaxFace F Q)
    (hl : (1/2 : ℝ) ^ A.rankV F * A.flags F ≤ (A.flags Q : ℝ) - W Q) :
    ((A.rankV S - 1).factorial : ℝ) / 3 ^ (A.rankV S - 1) ≤ (A.flags S : ℝ) - W S := by
  have he := rank_facet hf
  have hd := h.rank_mono
  have hn : A.rankV F ≤ A.rankV S - 1 := by omega
  have ht : A.rankV S - 1 - A.rankV F = A.rankV S - A.rankV Q := by omega
  have h' := binomial_loss hn
  rw [ht] at h'
  exact h'.trans (H.chain_loss hr h hf hl)

#print axioms Calibrated.propagate
#print axioms Calibrated.chain_loss
#print axioms Calibrated.dimension_loss
end Winter.Cloud

namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S : Finset E}

theorem full_cloud_rank (hs : affineSpan ℝ (S : Set E) = ⊤) :
    (polytope S).rankV (vertices S) = finrank ℝ E + 1 := by
  have ht : affineSpan ℝ (vertices S : Set E) = ⊤ := by
    rw [← affineSpan_convexHull,vertices_hull,affineSpan_convexHull,hs]
  obtain ⟨C,_⟩ := Makai.chart_exists S ht
  rw [Cloud.rankV,C.finrank_eq,finrank_prod,finrank_self,add_comm]

#print axioms full_cloud_rank
end Winter
