import NumericalBauerProfile
import NumericalExactFive
/-!
Use the exact index of the perturbed five-observation example at
parameter one. The family with fixed perturbation keeps the whole
extension profile on its nested Bauer simplex faces. The family with
scaled perturbation attains all larger indices below one. At one
we use all continuous functions on the same compact boundary.
-/
noncomputable section
open Set
namespace Winter.Numerical.Five
set_option backward.isDefEq.respectTransparency false

theorem exact_fixed_profile_continuum {r : ℝ} (hl : 700000/1475007 ≤ r)
    (hr : r ≤ 50000/50001) :
    ∃ s ∈ Icc (0:ℝ) 1, index (Example s) = r ∧
      ∀ p : unitInterval, p < 1 → ∀ k : ℝ, 1 ≤ k →
        (Interpolates s p k ↔ 50000/50001 + (p:ℝ) < (1-p)*k) := by
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' zero_le_one fixed_profile_continuous.continuousOn
    (show r ∈ Icc _ _ from ⟨exact_index_one.trans_le hl,hr.trans_eq index_exact.1.symm⟩)
  exact ⟨s,hs,he,interpolates_iff s⟩

namespace Threshold

theorem exact_realized_profile {r : ℝ} (hl : 700000/1475007 ≤ r)
    (hr : r ≤ 50000/50001) :
    ∃ s ∈ Icc (0:ℝ) 1, Profile s r := by
  obtain ⟨s,hs,he,_⟩ := exact_fixed_profile_continuum hl hr
  exact ⟨s,hs,he ▸ profile s⟩

theorem final_profile : Profile 1 (700000/1475007) := exact_index_one ▸ profile 1

end Threshold

theorem exact_path_final : index (Curve 1) = 700000/1475007 := by
  unfold Curve
  rw [path_one]
  exact exact_index_one

theorem exact_continuum {r : ℝ} (hl : 700000/1475007 ≤ r) (hr : r < 1) :
    ∃ s ∈ Ioc (0:ℝ) 1, MeanGraph.Unital U D (path s) ∧ MeanGraph.StrictData U D (path s) ∧
      index (Curve s) = r := by
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' zero_le_one continuous_path.continuousOn
    (show r ∈ Icc _ _ from ⟨exact_path_final.trans_le hl,hr.le.trans_eq path_initial.symm⟩)
  have hp : 0 < s := hs.1.lt_of_ne (by
    intro h
    subst s
    exact hr.ne (he.symm.trans path_initial))
  exact ⟨s,⟨hp,hs.2⟩,path_unital s,MeanGraph.strict U D _ (path_cube hp),he⟩

theorem exact_realization_with_retractions {r : ℝ} (hl : 700000/1475007 ≤ r) (hr : r ≤ 1) :
    ∃ E : Submodule ℝ C(Ω,ℝ), IsClosed (E : Set C(Ω,ℝ)) ∧ (1:C(Ω,ℝ)) ∈ E ∧
      FiniteInterpolation E ∧ States.Realizes E.subtypeₗᵢ r ∧ FiniteRetracts E.subtypeₗᵢ := by
  rcases hr.eq_or_lt with he|he
  · exact realization_with_retractions (by rw [he]; norm_num) hr
  obtain ⟨s,hs,_,_,h⟩ := exact_continuum hl he
  have hi := system_interpolates hs.1
  have hh := States.subspace_realized (system_closed s) (system_unit s) hi
  rw [system_index,h] at hh
  exact ⟨system s,system_closed s,system_unit s,hi,hh,curve_retracts hs.1⟩

#print axioms exact_fixed_profile_continuum
#print axioms Threshold.exact_realized_profile
#print axioms Threshold.final_profile
#print axioms exact_continuum
#print axioms exact_realization_with_retractions
end Winter.Numerical.Five
