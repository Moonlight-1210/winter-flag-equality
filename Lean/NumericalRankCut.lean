import NumericalAttainment
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! Rank bounds in arbitrary dimensions. The independence test works for
infinite-dimensional domains and avoids a rank convention for infinite ranges. -/
noncomputable section
open Set Module MeasureTheory
namespace Winter.Numerical

section Rank
variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {h : ℕ}

def RankCut (h : ℕ) (T : E →L[ℝ] F) : Prop :=
  ∀ w : Fin (h+1) → E, ¬ LinearIndependent ℝ (fun i => T (w i))

theorem rankCut_iff (h : ℕ) (T : E →L[ℝ] F) :
    RankCut h T ↔ FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧
      finrank ℝ (LinearMap.range T.toLinearMap) ≤ h := by
  let V := LinearMap.range T.toLinearMap
  constructor
  · intro hc
    have hv : Module.rank ℝ V < ↑(h+1 : ℕ) := by
      by_contra! hh
      obtain ⟨u,hu⟩ := exists_linearIndependent_of_le_rank hh
      choose w hw using fun i => T.toLinearMap.surjective_rangeRestrict (u i)
      have he : T.toLinearMap.rangeRestrict ∘ w = u := funext hw
      apply hc w
      rw [← he] at hu
      exact hu.map' V.subtype (LinearMap.ker_eq_bot.mpr V.subtype_injective)
    have hV : FiniteDimensional ℝ V :=
      Module.rank_lt_aleph0_iff.mp (hv.trans Cardinal.natCast_lt_aleph0)
    rw [← Module.finrank_eq_rank] at hv
    refine ⟨hV,?_⟩
    exact Nat.le_of_lt_succ (by exact_mod_cast hv)
  rintro ⟨hv,hh⟩ w hw
  have hi : LinearIndependent ℝ (T.toLinearMap.rangeRestrict ∘ w) :=
    LinearIndependent.of_comp V.subtype hw
  have hh' := hi.fintype_card_le_finrank.trans hh
  rw [Fintype.card_fin] at hh'
  omega

theorem RankCut.comp {T : E →L[ℝ] F} (ht : RankCut h T)
    (U : F →L[ℝ] G) (V : H →L[ℝ] E) : RankCut h (U.comp (T.comp V)) := by
  intro w hw
  exact ht (V ∘ w) (LinearIndependent.of_comp U.toLinearMap hw)

theorem RankCut.of_le {T S : E →L[ℝ] F} (ht : RankCut h T)
    (hle : LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap) : RankCut h S := by
  intro w hw
  choose v hv using fun i => hle (show S (w i) ∈ LinearMap.range S.toLinearMap from ⟨w i,rfl⟩)
  apply ht v
  rwa [show (fun i => T (v i)) = (fun i => S (w i)) from funext hv]

theorem RankCut.smul {T : E →L[ℝ] F} (ht : RankCut h T) (a : ℝ) : RankCut h (a • T) := by
  apply ht.of_le
  rintro _ ⟨x,rfl⟩
  exact ⟨a • x,map_smul T a x⟩

theorem closed_rankCut (h : ℕ) : IsClosed {T : E →L[ℝ] F | RankCut h T} := by
  unfold RankCut
  rw [ofPred_forall]
  apply isClosed_iInter
  intro w
  have hcont : Continuous (fun T : E →L[ℝ] F => fun i => T (w i)) := by fun_prop
  exact (isOpen_setOfPred_linearIndependent (𝕜:=ℝ)).isClosed_compl.preimage hcont

theorem compact_of_finite_range (T : E →L[ℝ] F)
    (ht : FiniteDimensional ℝ (LinearMap.range T.toLinearMap)) : IsCompactOperator T := by
  let _ := FiniteDimensional.proper ℝ (LinearMap.range T.toLinearMap)
  exact (isCompactOperator_id.comp_clm T.rangeRestrict).clm_comp
    (LinearMap.range T.toLinearMap).subtypeL

end Rank

def rankTests (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (h : ℕ) : Set ℝ :=
  {r | ∃ T : E →L[ℝ] E, ‖T‖ = 1 ∧ RankCut h T ∧ radius T = r}

def rankIndex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (h : ℕ) : ℝ :=
  sInf (rankTests E h)

def finiteRankIndex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ :=
  sInf {r | ∃ T : E →L[ℝ] E, ‖T‖ = 1 ∧ FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧
    radius T = r}

def compactIndex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ :=
  sInf {r | ∃ T : E →L[ℝ] E, ‖T‖ = 1 ∧ IsCompactOperator T ∧ radius T = r}

section Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : ℕ}

theorem rankTests_nonempty [Nontrivial E] (hh : 1 ≤ h) : (rankTests E h).Nonempty := by
  obtain ⟨_,T,ht,hr,rfl⟩ := MeanGraph.rankOne_nonempty (E:=E)
  exact ⟨_,T,ht,(rankCut_iff _ _).mpr
    ⟨Module.finite_of_finrank_pos (zero_lt_one.trans_eq hr.symm),hr.trans_le hh⟩,rfl⟩

theorem rankIndex_le {T : E →L[ℝ] E} (ht : ‖T‖ = 1) (hr : RankCut h T) :
    rankIndex E h ≤ radius T := by
  refine csInf_le ?_ (show radius T ∈ rankTests E h from ⟨T,ht,hr,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨S,_,_,rfl⟩
  exact radius_nonneg S

theorem index_le_rankIndex [Nontrivial E] (hh : 1 ≤ h) : index E ≤ rankIndex E h := by
  apply le_csInf (rankTests_nonempty hh)
  rintro _ ⟨T,ht,_,rfl⟩
  exact index_le T ht

theorem rankIndex_range [Nontrivial E] (hh : 1 ≤ h) : rankIndex E h ∈ Icc (0:ℝ) 1 := by
  obtain ⟨_,T,ht,hr,rfl⟩ := rankTests_nonempty (E:=E) hh
  exact ⟨(index_nonneg _).trans (index_le_rankIndex hh),
    (rankIndex_le ht hr).trans ((radius_le _).trans_eq ht)⟩

theorem rankIndex_one : rankIndex E 1 = rankOneIndex E := by
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨T,ht,hr,rfl⟩
    obtain ⟨hfd,hf⟩ := (rankCut_iff _ _).mp hr
    have hn : 0 < finrank ℝ (LinearMap.range T.toLinearMap) := by
      apply Module.finrank_pos_iff.mpr
      by_contra! hh
      have hz : T = 0 := by
        ext x
        exact congrArg Subtype.val (Subsingleton.elim (T.toLinearMap.rangeRestrict x) 0)
      rw [hz,norm_zero] at ht
      exact zero_ne_one ht
    exact ⟨T,ht,by omega,rfl⟩
  rintro ⟨T,ht,hr,rfl⟩
  exact ⟨T,ht,(rankCut_iff _ _).mpr
    ⟨Module.finite_of_finrank_pos (zero_lt_one.trans_eq hr.symm),hr.le⟩,rfl⟩

theorem stable_of_minimizer {T : E →L[ℝ] E} (ht : ‖T‖ = 1) (hv : radius T = index E)
    (hfd : FiniteDimensional ℝ (LinearMap.range T.toLinearMap))
    (hr : finrank ℝ (LinearMap.range T.toLinearMap) ≤ h) :
    rankIndex E h = index E ∧ finiteRankIndex E = index E ∧ compactIndex E = index E := by
  have hc := compact_of_finite_range T hfd
  have hcut : RankCut h T := (rankCut_iff _ _).mpr ⟨hfd,hr⟩
  have aux (P : (E →L[ℝ] E) → Prop) (hp : P T) :
      sInf {r | ∃ S : E →L[ℝ] E,
        ‖S‖ = 1 ∧ P S ∧ radius S = r} = index E := by
    have hw : index E ∈ {r | ∃ S : E →L[ℝ] E,
        ‖S‖ = 1 ∧ P S ∧ radius S = r} := ⟨T,ht,hp,hv⟩
    have hl : ∀ r ∈ {r | ∃ S : E →L[ℝ] E,
        ‖S‖ = 1 ∧ P S ∧ radius S = r}, index E ≤ r := by
      rintro _ ⟨S,hs,_,rfl⟩
      exact index_le S hs
    exact le_antisymm (csInf_le ⟨_,hl⟩ hw) (le_csInf ⟨_,hw⟩ hl)
  exact ⟨aux (RankCut _) hcut,aux (fun S => FiniteDimensional ℝ (LinearMap.range S.toLinearMap)) hfd,
    aux (fun S => IsCompactOperator S) hc⟩

end Tests

namespace MeanGraph
variable {M I J Y : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    [μ.OuterRegular] [NullSingletonClass μ] [Fintype J] [Fintype I]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Y →ₗᵢ[ℝ] (J → ℝ)) (q : I → StrongDual ℝ Y) [Nontrivial Y]

theorem stable_indices : rankIndex (MeanGraph μ D q) (finrank ℝ Y) = index (MeanGraph μ D q) ∧
    finiteRankIndex (MeanGraph μ D q) = index (MeanGraph μ D q) ∧
    compactIndex (MeanGraph μ D q) = index (MeanGraph μ D q) := by
  obtain ⟨T,_,hfd,hr,ht,hv⟩ := index_attained μ D q
  exact stable_of_minimizer ht hv hfd hr

end MeanGraph
#print axioms rankCut_iff
#print axioms closed_rankCut
#print axioms compact_of_finite_range
#print axioms rankIndex_one
#print axioms MeanGraph.stable_indices
end Winter.Numerical
