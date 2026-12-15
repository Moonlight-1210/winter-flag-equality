import NumericalRetraction
/-!
Probability partitions with arbitrary positive means. Finite
interpolation is simultaneous, positive, and preserves the unit.
The prescribed set need not meet every class of the partition.
-/
noncomputable section
open Set MeasureTheory
namespace Winter.Numerical
variable {M I : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    [μ.OuterRegular] [NullSingletonClass μ]

private theorem small_bump {A B : Set M} (ha : A.Finite) (hb : B.Finite) (hd : Disjoint A B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : C(M,ℝ), (∀ x, u x ∈ Icc (0:ℝ) 1) ∧ mean μ u < δ ∧
      (∀ x ∈ A, u x = 1) ∧ ∀ x ∈ B, u x = 0 := by
  obtain ⟨U,hu,ho,hw⟩ := A.exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal δ)
    (by rw [ha.measure_zero μ]; exact ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨u,hu₀,hu₁,h⟩ := exists_continuous_zero_one_of_isClosed
    (hb.isClosed.union ho.isClosed_compl) ha.isClosed
    (hd.union_right (disjoint_compl_right_iff_subset.mpr hu)).symm
  refine ⟨u,h,?_,fun _ hx => hu₁ hx,fun _ hx => hu₀ (Or.inl hx)⟩
  have hl (x : M) : u x ≤ U.indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (h x).2
    rw [indicator_of_notMem hx,show u x = 0 from hu₀ (Or.inr hx)]
  rw [mean_apply]
  apply lt_of_le_of_lt (integral_mono
    (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((integrable_const _).indicator ho.measurableSet) hl)
  rw [integral_indicator_const _ ho.measurableSet,smul_eq_mul,mul_one]
  exact ENNReal.toReal_lt_of_lt_ofReal hw

variable [Fintype I] [Nonempty I] [DecidableEq I]

theorem prescribed_partition {S : Set M} (hS : S.Finite) (r : M → I)
    (β : I → ℝ) (hβ : ∀ i, 0 < β i) (h1 : ∑ i, β i = 1) :
    ∃ w : I → C(M,ℝ), (∀ i x, 0 ≤ w i x) ∧ (∀ x, ∑ i, w i x = 1) ∧
      (∀ i, mean μ (w i) = β i) ∧ ∀ i, ∀ x ∈ S, w i x = if i = r x then 1 else 0 := by
  have h (i : I) : ∃ u : C(M,ℝ), (∀ x, 0 ≤ u x) ∧ mean μ u < β i ∧
      ∀ x ∈ S, u x = if i = r x then 1 else 0 := by
    let A := {x ∈ S | i = r x}
    obtain ⟨u,h₀,hu,h₁,h₂⟩ := small_bump μ (show A.Finite from hS.sep _)
      (hS.sdiff (t := A)) disjoint_sdiff_right (hβ i)
    refine ⟨u,fun x => (h₀ x).1,hu,?_⟩
    intro x hx
    split
    · next h => exact h₁ x ⟨hx,h⟩
    next h => exact h₂ x ⟨hx,fun hh => h hh.2⟩
  choose u hu hm he using h
  let d (x : M) := max 1 (∑ i, u i x)
  have hd (x : M) : 1 ≤ d x := le_max_left _ _
  have hp (x : M) : 0 < d x := zero_lt_one.trans_le (hd x)
  let v (i) : C(M,ℝ) := ⟨fun x => u i x/d x,
    (u i).continuous.div (by unfold d; fun_prop) (fun x => (hp x).ne')⟩
  let V := ∑ i, v i
  have hv (i : I) (x : M) : 0 ≤ v i x := div_nonneg (hu i x) (hp x).le
  have hm' (i) : mean μ (v i) < β i := by
    apply lt_of_le_of_lt _ (hm i)
    rw [mean_apply,mean_apply]
    exact integral_mono
      ((v i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((u i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun x => div_le_self (hu i x) (hd x))
  have hV (x) : V x = (∑ i, u i x)/d x := by
    simp [V,v,Finset.sum_div]
  have hle (x) : V x ≤ 1 := by
    rw [hV,div_le_iff₀ (hp x),one_mul]
    exact le_max_right _ _
  have hlt : mean μ V < 1 := by
    unfold V
    rw [map_sum,← h1]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hm' i)
  let c i := (β i - mean μ (v i))/(1-mean μ V)
  have hc : ∑ i, c i = 1 := by
    unfold c
    rw [← Finset.sum_div,Finset.sum_sub_distrib,h1,← map_sum]
    exact div_self (sub_pos.mpr hlt).ne'
  let w i := v i + c i • (1-V)
  have hw (i x) : w i x = v i x + c i * (1-V x) := rfl
  refine ⟨w,?_,?_,?_,?_⟩
  · intro i x
    rw [hw]
    exact add_nonneg (hv i x) (mul_nonneg
      (div_nonneg (sub_nonneg.mpr (hm' i).le) (sub_nonneg.mpr hlt.le)) (sub_nonneg.mpr (hle x)))
  · intro x
    simp only [hw,Finset.sum_add_distrib,← Finset.sum_mul,hc,one_mul]
    have h : (∑ i, v i x) = V x := by simp [V]
    rw [h]
    ring
  · intro i
    unfold w c
    rw [map_add,map_smul,map_sub,mean_one,smul_eq_mul,div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
    ring
  intro i x hx
  have h : (∑ i, u i x) = 1 := by simp [fun j => he j x hx]
  have hd' : d x = 1 := by unfold d; rw [h,max_self]
  rw [hw,hV,h,hd']
  simp [v,hd',he i x hx]

#print axioms prescribed_partition
end Winter.Numerical


namespace Winter.Numerical.States
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] (D : X →ₗᵢ[ℝ] C(M,ℝ))

theorem weighted_retract {s : Set M} [Fintype s] [DecidableEq s] (hs : s.Nonempty)
    (v : s → X) (h₀ : ∀ i x, 0 ≤ D (v i) x) (h₁ : ∀ x, ∑ i, D (v i) x = 1)
    (hδ : ∀ i j : s, D (v i) j = if i = j then 1 else 0) :
    AffineRetract D (convexHull ℝ (point D '' s)) := by
  let T : (s → ℝ) →L[ℝ] X := ∑ i, (ContinuousLinearMap.proj i).smulRight (v i)
  have hT (y : s → ℝ) (x : M) : D (T y) x = ∑ i, y i * D (v i) x := by
    simp [T]
  have he : D (T 1) = 1 := by ext x; simp [hT,h₁]
  refine finite_retract D hs he T ?_ ?_ rfl
  · apply T.opNorm_le_of_unit_norm zero_le_one
    intro y hy
    rw [← D.norm_map,ContinuousMap.norm_le _ zero_le_one]
    intro x
    rw [hT,Real.norm_eq_abs,← h₁ x]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [abs_mul,abs_of_nonneg (h₀ i x)]
    exact mul_le_of_le_one_left (h₀ i x) (by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans_eq hy)
  intro y i
  rw [hT]
  simp [hδ]

#print axioms weighted_retract
end Winter.Numerical.States
