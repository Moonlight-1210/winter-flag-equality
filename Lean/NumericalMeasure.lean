import NumericalBump
import NumericalGraph
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
Dominated constraints on continuous functions. A single finite Borel
measure with null singletons suffices, even for vector-valued constraints.
The proof uses outer regularity at singletons only.
-/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Winter.Numerical
variable {M X Y : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem peaks_of_domination (μ : Measure M) [IsFiniteMeasure μ] [μ.OuterRegular]
    [NullSingletonClass μ] {L : C(M,ℝ) →L[ℝ] Y}
    (h : ∀ b : C(M,ℝ), ‖L b‖ ≤ ∫ t, |b t| ∂μ) : SmallPeaks L := by
  intro p δ hδ
  obtain ⟨U,hU,ho,hm⟩ := ({p}:Set M).exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal δ)
    (by rw [measure_singleton]; exact ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨a,hz,hp,hb⟩ := exists_continuous_zero_one_of_isClosed ho.isClosed_compl
    (isClosed_singleton (x := p)) (disjoint_compl_left.mono_right hU)
  refine ⟨a,hp (mem_singleton p),hb,fun u hu => ?_⟩
  apply (h u).trans
  have hf : Integrable (fun t => |u t|) μ :=
    u.continuous.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : ∀ t, |u t| ≤ U.indicator (fun _ => (1:ℝ)) t := by
    intro t
    rw [abs_of_nonneg (hu t).1]
    by_cases ht : t ∈ U
    · rw [indicator_of_mem ht]
      exact (hu t).2.trans (hb t).2
    rw [indicator_of_notMem ht]
    exact (hu t).2.trans_eq (hz ht)
  apply (integral_mono hf ((integrable_const (1:ℝ)).indicator ho.measurableSet) hd).trans
  rw [integral_indicator_const _ ho.measurableSet, smul_eq_mul, mul_one, measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm.le).trans_eq (ENNReal.toReal_ofReal hδ.le)

theorem base_of_domination (μ : Measure M) [IsFiniteMeasure μ] [μ.OuterRegular]
    [NullSingletonClass μ] {R : X →L[ℝ] C(M,ℝ)} {Q : X →L[ℝ] Y} {L : C(M,ℝ) →L[ℝ] Y}
    (hnorm : ∀ x : X, ‖x‖ = max ‖R x‖ ‖Q x‖)
    (hsurj : Function.Surjective R) (hfactor : ∀ x, Q x = L (R x))
    (h : ∀ b : C(M,ℝ), ‖L b‖ ≤ ∫ t, |b t| ∂μ) (T : X →L[ℝ] X) :
    ‖R.comp T‖ ≤ radius T :=
  base_estimate hnorm hsurj hfactor (peaks_of_domination μ h) T

theorem graph_domination_exact (μ : Measure M) [IsFiniteMeasure μ] [μ.OuterRegular]
    [NullSingletonClass μ] [Nontrivial X] {R : X →L[ℝ] C(M,ℝ)} {q w : StrongDual ℝ X}
    {L : StrongDual ℝ C(M,ℝ)} {d : ℝ}
    (hnorm : ∀ x : X, ‖x‖ = max ‖R x‖ |q x|)
    (hw : ‖w‖ = 1) (hgap : ∀ x : X, ‖x‖ ≤ 1 → |w x| + d*|q x| ≤ 1)
    (hsurj : Function.Surjective R) (hf : ‖d • L‖ = 1)
    (hd : 0 < d) (hd' : d < 1) (hgraph : ∀ x, q x = L (R x))
    (h : ∀ b : C(M,ℝ), ‖L b‖ ≤ ∫ t, |b t| ∂μ) :
    index X = max d (1-d) ∧ rankOneIndex X = max d (1-d) := by
  apply graph_index_exact hnorm hw hgap hsurj hf hd hd'
  · intro x
    rw [hgraph]
    rfl
  exact base_of_domination μ (fun x => by rw [Real.norm_eq_abs,hnorm]) hsurj hgraph h

#print axioms peaks_of_domination
#print axioms base_of_domination
#print axioms graph_domination_exact
end Winter.Numerical
