import NumericalMeasure

/-!
Splitting a finite outer regular measure with null singletons on a
compact space. The selected subset is open. No countability or
metrizability assumption is used.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace Winter.Numerical
variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] [μ.OuterRegular] [NullSingletonClass μ]

private theorem enlarge {a ε : ℝ} (ha : a ≤ μ.real univ) (he : 0 < ε)
    {s : Set M} (ho : IsOpen s) (hs : μ.real s ≤ a) :
    ∃ t : Set M, IsOpen t ∧ μ.real t ≤ a ∧ s ⊆ t ∧ a-ε ≤ μ.real t := by
  classical
  have hp (p : M) : ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ μ.real U ≤ ε := by
    obtain ⟨U,hU,hU',hm⟩ := ({p}:Set M).exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal ε)
      (by rw [measure_singleton]; exact ENNReal.ofReal_pos.mpr he)
    exact ⟨U,hU',hU (mem_singleton _),ENNReal.toReal_le_of_le_ofReal he.le hm.le⟩
  choose U hU hmem hle using hp
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun p _ => mem_iUnion.mpr ⟨p,hmem p⟩)
  have hstep (G : Finset M) :
      ∃ t : Set M, IsOpen t ∧ μ.real t ≤ a ∧ s ⊆ t ∧
        (a-ε ≤ μ.real t ∨ (⋃ i ∈ G, U i) ⊆ t) := by
    induction G using Finset.induction_on with
    | empty => exact ⟨s,ho,hs,Subset.rfl,Or.inr (by simp)⟩
    | @insert i G _ ih =>
      obtain ⟨t,ht,hm,hst,hh⟩ := ih
      rcases hh with h|h
      · exact ⟨t,ht,hm,hst,Or.inl h⟩
      by_cases hl : μ.real (U i ∪ t) ≤ a
      · refine ⟨U i ∪ t, (hU i).union ht,hl,hst.trans subset_union_right,Or.inr ?_⟩
        rw [Finset.set_biUnion_insert]
        exact union_subset_union_right _ h
      exact ⟨t,ht,hm,hst,Or.inl (by linarith [hle i,measureReal_union_le (μ := μ) (U i) t])⟩
  obtain ⟨t,ht,hm,hst,h⟩ := hstep F
  refine ⟨t,ht,hm,hst,h.elim id (fun h' => ?_)⟩
  exact (sub_le_self _ he.le).trans (ha.trans (measureReal_mono (hF.trans h')))

theorem measure_split_open {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ μ.real univ) :
    ∃ U : Set M, IsOpen U ∧ μ.real U = a := by
  let S := {s : Set M // IsOpen s ∧ μ.real s ≤ a}
  have step (n : ℕ) (s : S) : ∃ t : S, s.val ⊆ t.val ∧ a-1/((n:ℝ)+1) ≤ μ.real t.val := by
    obtain ⟨t,ht,h,hst,h'⟩ := enlarge μ ha' (show 0 < 1/((n:ℝ)+1) by positivity)
      s.property.1 s.property.2
    exact ⟨⟨t,ht,h⟩,hst,h'⟩
  choose next hsub hle using step
  let f : ℕ → S := Nat.rec ⟨∅,isOpen_empty,by simpa using ha⟩ next
  let g : ℕ → Set M := fun n => (f n).val
  have hg : Monotone g := monotone_nat_of_le_succ (fun n => hsub n (f n))
  refine ⟨⋃ n, g n,isOpen_iUnion (fun n => (f n).property.1),le_antisymm ?_ ?_⟩
  · apply ENNReal.toReal_le_of_le_ofReal ha
    apply le_of_tendsto (tendsto_measure_iUnion_atTop hg)
    exact Eventually.of_forall fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) ha).mpr (f n).property.2
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
  have hm : a-1/((n:ℝ)+1) ≤ μ.real (⋃ i, g i) :=
    (hle n (f n)).trans (measureReal_mono (subset_iUnion g (n+1)))
  linarith

#print axioms measure_split_open
end Winter.Numerical
