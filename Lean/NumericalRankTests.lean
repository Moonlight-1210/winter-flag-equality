import NumericalRankCriterion

/-! Strict-base threshold tests at an arbitrary prescribed rank. -/
noncomputable section
open Set MeasureTheory Module
namespace Winter.Numerical.MeanGraph
set_option backward.isDefEq.respectTransparency false

variable {M I J Y : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    [μ.OuterRegular] [NullSingletonClass μ] [Fintype J] [Fintype I]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Y →ₗᵢ[ℝ] (J → ℝ)) (q : I → StrongDual ℝ Y)

section Rank
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem rankIndex_mul_norm {h : ℕ} {c : ℝ} (hc : c ≤ rankIndex E h)
    (T : E →L[ℝ] E) (ht : RankCut h T) : c * ‖T‖ ≤ radius T := by
  by_cases hz : T = 0
  · rw [hz,norm_zero,mul_zero]
    exact radius_nonneg _
  have hp := norm_pos_iff.mpr hz
  let S := ‖T‖⁻¹ • T
  have hs : ‖S‖ = 1 := by
    unfold S
    exact (norm_smul_of_nonneg (inv_pos.mpr hp).le T).trans (inv_mul_cancel₀ hp.ne')
  have hS : RankCut h S := ht.smul _
  have hm : radius S ∈ rankTests E h :=
    ⟨S,hs,hS,rfl⟩
  have hb : BddBelow (rankTests E h) := by
    refine ⟨0,?_⟩
    rintro _ ⟨U,_,_,rfl⟩
    exact radius_nonneg _
  rw [← le_div_iff₀ hp]
  apply (hc.trans (csInf_le hb hm)).trans
  apply Real.sSup_le _ (div_nonneg (radius_nonneg _) hp.le)
  rintro _ ⟨x,φ,hx,hφ,he,rfl⟩
  change |φ (‖T‖⁻¹ • T x)| ≤ _
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (value_le T hx hφ he) hp.le

end Rank

def RankThreshold (hcap : ℕ) (c : ℝ) : Prop :=
  ∀ z : Y, ‖z‖ < 1 → (∀ i, |q i z| ≤ 1) →
  ∀ A : Y × (J → ℝ) →L[ℝ] Y, RankCut hcap A →
  ∀ r : ℝ, 0 ≤ r → Admissible D q z A r → ∀ i, c * |q i (A (z,1))| ≤ r

theorem rankThreshold_of_operators {hcap : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hop : ∀ T : MeanGraph μ D q →L[ℝ] MeanGraph μ D q, RankCut hcap T →
      LinearMap.range T.toLinearMap ≤ LinearMap.range (C μ D q).toLinearMap →
      c * ‖T‖ ≤ radius T) : RankThreshold D q hcap c := by
  intro z hz hz' A hA r hr had i
  obtain ⟨P,hP,hP',he⟩ := decode μ D q z hz hz'
  let T := (C μ D q).comp (A.comp P)
  have hT : radius T ≤ r := by
    apply radius_le_active (norming μ D q) hr
    · intro x hx
      change ‖R μ D q (C μ D q (A (P x)))‖ ≤ r
      rw [R_C]
      exact (had _ (hP' x hx)).1
    intro j x hx hj
    change |q j (A (P x))| ≤ r
    apply (had _ (hP' x hx)).2
    rw [hP]
    exact hj
  have ht : |q i (A (z,1))| ≤ ‖T‖ := by
    have hset : IsClosed {w | |q i (A w)| ≤ ‖T‖} := isClosed_le (by fun_prop) continuous_const
    apply closure_minimal _ hset he
    rintro _ ⟨x,hx,rfl⟩
    have hk := ((norming μ D q _ _).mp (T.le_opNorm x)).2 i
    exact hk.trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  have hrange : LinearMap.range T.toLinearMap ≤ LinearMap.range (C μ D q).toLinearMap := by
    rintro _ ⟨x,rfl⟩
    exact ⟨A (P x),rfl⟩
  exact (mul_le_mul_of_nonneg_left ht hc).trans ((hop T (hA.comp _ _) hrange).trans hT)

theorem operators_of_rankThreshold {hcap : ℕ} {c : ℝ} (hc : c ≤ 1)
    (h : RankThreshold D q hcap c) (T : MeanGraph μ D q →L[ℝ] MeanGraph μ D q)
    (hT : RankCut hcap T) (hn : ‖T‖ = 1) : c ≤ radius T := by
  by_contra! ht
  have hp := (radius_nonneg T).trans_lt ht
  have hh : radius T / c < 1 := (div_lt_iff₀ hp).mpr (by simpa using ht)
  obtain ⟨x,hx,hx'⟩ := T.exists_lt_apply_of_lt_opNorm (hh.trans_eq hn.symm)
  have hbase (y) (hy : ‖y‖ ≤ 1) : ‖R μ D q (T y)‖ ≤ radius T :=
    (((R μ D q).comp T).le_opNorm y).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hy).trans (base μ D q T))
  have hzx := (norming μ D q _ _).mp (le_refl ‖x‖)
  have hz := ((norm_L_le μ D q x).trans hzx.1).trans_lt hx
  let A := (L μ D q).comp (T.comp (encode μ D q x))
  have ha : Admissible D q (L μ D q x) A (radius T) := by
    intro w hw
    have he := encode_bound μ D q x hx.le w hw
    refine ⟨(norm_L_le μ D q _).trans (hbase _ he),?_⟩
    intro j hj
    have hq : ‖Q μ D q j‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
      intro y hy
      rw [Real.norm_eq_abs]
      exact ((norming μ D q y _).mp hy.le).2 j
    exact saturated_bound T hq (x := encode μ D q x w) ⟨he,hj⟩
  have h₁ := h _ hz (fun i => (hzx.2 i).trans hx.le) A (hT.comp _ _) _ (radius_nonneg _) ha
  apply hx'.not_ge
  apply (norming μ D q _ _).mpr
  constructor
  · exact (hbase _ hx.le).trans ((le_div_iff₀ hp).mpr
      (mul_le_of_le_one_right (radius_nonneg _) hc))
  intro i
  have h₂ := h₁ i
  change c * |q i (L μ D q (T (encode μ D q x (L μ D q x,1))))| ≤ _ at h₂
  rw [encode_self,mul_comm] at h₂
  exact (le_div_iff₀ hp).mpr h₂

theorem rankIndex_finite [Nontrivial Y] {h : ℕ} (hh : 1 ≤ h)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    c ≤ rankIndex (MeanGraph μ D q) h ↔ RankThreshold D q h c := by
  constructor
  · intro h
    exact rankThreshold_of_operators μ D q hc (fun T ht _ => rankIndex_mul_norm h T ht)
  intro h
  apply le_csInf (rankTests_nonempty hh)
  rintro _ ⟨T,ht,hr,rfl⟩
  exact operators_of_rankThreshold μ D q hc' h T hr ht

#print axioms rankIndex_finite
end Winter.Numerical.MeanGraph
