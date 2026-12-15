import WinterCaps
import WinterChainLoss
import WinterIncidence

/-! Strictness in Winter's inequality is quantitatively separated
from equality on the class of two-level polytopes. -/
noncomputable section
open scoped Classical
open Set Module
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {W : Finset L → ℝ}

theorem Forbidden.flag_loss (hb : A.Forbidden) (ht : A.TwoLevel A.P)
    (H : A.Calibrated W) :
    ∃ d : ℕ, d ≤ A.rankV A.P - 1 ∧
      ((A.rankV A.P - 1 - d).factorial : ℝ) * ((1/2:ℝ)^d * d.factorial) ≤
        (A.flags A.P : ℝ) - W A.P := by
  obtain ⟨Q,F,x,y,u,hq,h,hx,hy,hu,hsmall,_,hgap⟩ := hb.witness ht
  have hr := reached_of_ex .root hq
  have hl := H.witness_loss hr h hx hy hu hsmall hgap
  have he := rank_facet h
  have hd := hq.rank_mono
  refine ⟨A.rankV F,by omega,?_⟩
  rw [show A.rankV A.P - 1 - A.rankV F = A.rankV A.P - A.rankV Q by omega]
  exact H.chain_loss .root hq h hl

theorem Forbidden.gap (hb : A.Forbidden) (ht : A.TwoLevel A.P) (H : A.Calibrated W) :
    ((A.rankV A.P - 1).factorial : ℝ) / 3 ^ (A.rankV A.P - 1) ≤
      (A.flags A.P : ℝ) - W A.P := by
  obtain ⟨d,hd,h⟩ := hb.flag_loss ht H
  exact (binomial_loss hd).trans h

#print axioms Forbidden.flag_loss
#print axioms Forbidden.gap
end Winter.Cloud

namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S : Finset E}

/-- Positive absolute gap on two-level polytopes outside the equality class. -/
theorem two_level_flag_gap (hs : affineSpan ℝ (S : Set E) = ⊤)
    (ht : (polytope S).TwoLevel (vertices S))
    (hn : ¬ HannerFace (convexHull ℝ (S : Set E))) :
    ((finrank ℝ E).factorial : ℝ) / 3 ^ finrank ℝ E ≤
      (allFlagCount (convexHull ℝ (S : Set E)) : ℝ) - W (convexHull ℝ (S : Set E)) := by
  have hn' := generators_nonempty hs
  have hb : (polytope S).Forbidden := by
    by_contra hh
    exact hn ((hannerFace_iff_rows hn').mpr ⟨ht,hh⟩)
  have hd := hb.gap ht ((polytope S).actual (vertices_nonempty hn'))
  change (((polytope S).rankV (vertices S) - 1).factorial : ℝ) /
      3 ^ ((polytope S).rankV (vertices S) - 1) ≤
      ((polytope S).flags (polytope S).P : ℝ) -
        (polytope S).mass (polytope S).primal (vertices S) at hd
  rw [full_cloud_rank hs,Nat.add_sub_cancel,flags_eq_card S hn',mass_eq_W hs] at hd
  rw [allFlagCount_eq]
  exact hd

/-- Any smaller defect is zero. No a priori face classification is assumed. -/
theorem two_level_rigidity (hs : affineSpan ℝ (S : Set E) = ⊤)
    (ht : (polytope S).TwoLevel (vertices S))
    (hl : (allFlagCount (convexHull ℝ (S : Set E)) : ℝ) - W (convexHull ℝ (S : Set E)) <
      ((finrank ℝ E).factorial : ℝ) / 3 ^ finrank ℝ E) :
    HannerFace (convexHull ℝ (S : Set E)) ∧
      W (convexHull ℝ (S : Set E)) = allFlagCount (convexHull ℝ (S : Set E)) := by
  have hh : HannerFace (convexHull ℝ (S : Set E)) :=
    by_contra fun h => hl.not_ge (two_level_flag_gap hs ht h)
  exact ⟨hh,hh.all_flag_equality hs⟩

#print axioms two_level_flag_gap
#print axioms two_level_rigidity
end Winter
