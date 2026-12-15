import NumericalRankCut

/-! A compact criterion for every prescribed rank cap. -/
noncomputable section
open Set MeasureTheory Module
namespace Winter.Numerical.MeanGraph
set_option backward.isDefEq.respectTransparency false

variable {M I J Y : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    [μ.OuterRegular] [NullSingletonClass μ] [Fintype J] [Fintype I]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Y →ₗᵢ[ℝ] (J → ℝ)) (q : I → StrongDual ℝ Y)

variable {h : ℕ}

def RankData (h : ℕ) (p : Data J Y) : Prop :=
  CompactData D q false p ∧ RankCut h p.2.1

theorem compact_rankData (h : ℕ) :
    IsCompact {p : Data J Y | RankData D q h p} :=
  (compact_data D q false).inter_right
    ((closed_rankCut h).preimage (show Continuous (fun p : Data J Y => p.2.1) by fun_prop))

theorem rankData_of_strict {c : ℝ} (hc : c ≤ 1)
    (T : MeanGraph μ D q →L[ℝ] MeanGraph μ D q)
    (hT : RankCut h T) (hn : ‖T‖ = 1) (ht : radius T < c) :
    c ∈ (fun p : Data J Y => p.2.2) '' {p | RankData D q h p} := by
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
  let z := L μ D q x
  have hz' : ∀ i, |q i z| ≤ 1 := fun i => (hzx.2 i).trans hx.le
  have hh₀ : ∃ i, radius T < c * |q i (A (z,1))| := by
    by_contra! hi
    apply hx'.not_ge
    apply (norming μ D q _ _).mpr
    constructor
    · exact (hbase _ hx.le).trans ((le_div_iff₀ hp).mpr
        (mul_le_of_le_one_right (radius_nonneg _) hc))
    intro i
    have h₂ := hi i
    change c * |q i (L μ D q (T (encode μ D q x (L μ D q x,1))))| ≤ _ at h₂
    rw [encode_self,mul_comm] at h₂
    exact (le_div_iff₀ hp).mpr h₂
  obtain ⟨i,hi⟩ := hh₀
  have hA : RankCut h A := hT.comp _ _
  have hr := radius_nonneg T
  let t := |q i (A (z,1))|
  have ht₀ : 0 < t := lt_of_not_ge (fun h =>
    hi.not_ge ((mul_nonpos_of_nonneg_of_nonpos hp.le h).trans hr))
  let U := t⁻¹ • A
  have had : Admissible D q z U c := by
    intro w hw
    have hh : t⁻¹*radius T ≤ c := (inv_mul_le_iff₀ ht₀).mpr (by rw [mul_comm]; exact hi.le)
    constructor
    · change ‖t⁻¹ • A w‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht₀)]
      exact (mul_le_mul_of_nonneg_left (ha _ hw).1 (inv_pos.mpr ht₀).le).trans hh
    intro j hj
    change |q j (t⁻¹ • A w)| ≤ _
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ht₀)]
    exact (mul_le_mul_of_nonneg_left ((ha _ hw).2 j hj) (inv_pos.mpr ht₀).le).trans hh
  refine ⟨(z,U,c),⟨⟨hz.le,hz',norm_bound D q hz.le had hc,⟨hp.le,hc⟩,
    fun e => Bool.noConfusion e,⟨i,?_⟩,?_⟩,hA.smul _⟩,rfl⟩
  · change |q i (t⁻¹ • A (z,1))| = 1
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ht₀)]
    exact inv_mul_cancel₀ ht₀.ne'
  exact fun w hw => had w (StrictPair.feasible D q hw)

variable [Nontrivial Y]

theorem rankData_of_le (hh : 1 ≤ h) {c : ℝ} (hc : c < 1)
    (hi : rankIndex (MeanGraph μ D q) h ≤ c) :
    ∃ (z : Y) (A : Y × (J → ℝ) →L[ℝ] Y), RankData D q h (z,A,c) := by
  have hs := ((compact_rankData D q h).image
    (show Continuous (fun p : Data J Y => p.2.2) by fun_prop)).isClosed
  have hm : c ∈ closure (Ioo c 1) := by rw [closure_Ioo hc.ne]; simp [hc.le]
  have hsub : Ioo c 1 ⊆ (fun p : Data J Y => p.2.2) '' {p | RankData D q h p} := by
    intro r hr
    by_contra hf
    apply (hi.trans_lt hr.1).not_ge
    apply le_csInf (rankTests_nonempty hh)
    rintro _ ⟨T,ht,hrank,rfl⟩
    exact le_of_not_gt (fun hv => hf (rankData_of_strict μ D q hr.2.le T hrank ht hv))
  obtain ⟨⟨z,A,t⟩,hp,rfl⟩ := closure_minimal hsub hs hm
  exact ⟨z,A,hp⟩

omit [Nontrivial Y] in
theorem transfer_rankData {z : Y} {A : Y × (J → ℝ) →L[ℝ] Y} {r : ℝ}
    (hd : RankData D q h (z,A,r)) :
    ∃ T : MeanGraph μ D q →L[ℝ] MeanGraph μ D q, RankCut h T ∧
      LinearMap.range T.toLinearMap ≤ LinearMap.range (C μ D q).toLinearMap ∧
      1 ≤ ‖T‖ ∧ radius T ≤ r := by
  obtain ⟨⟨hz,hz',_,hr,_,⟨i,hi⟩,had⟩,hA⟩ := hd
  obtain ⟨P,hP,hP',he⟩ := decode_closed μ D q z hz hz'
  let T := (C μ D q).comp (A.comp P)
  have hs (x) (hx : ‖x‖ ≤ 1) :
      ‖A (P x)‖ ≤ r ∧ ∀ j, |q j (P x).1| = 1 → |q j (A (P x))| ≤ r := by
    obtain ⟨hw,he'⟩ := hP' x hx
    apply ClosedTests.bound D q had (P x) hw _ he'
    intro j
    rw [hP,← Real.norm_eq_abs]
    apply (norm_le_pi_norm (D (L μ D q x)) j).trans
    rw [D.norm_map]
    exact (norm_L_le μ D q x).trans ((norming μ D q x _).mp hx).1
  refine ⟨T,hA.comp _ _,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨A (P x),rfl⟩
  · let f := (q i).comp A
    have hn (ε : ℝ) (hε : 0 < ε) : (1:ℝ) ≤ ‖T‖*(1+ε)+‖f‖*ε := by
      obtain ⟨x,hx,hx'⟩ := he ε hε
      have h₁ : |f (P x)| ≤ ‖T‖*(1+ε) :=
        (((norming μ D q _ _).mp (T.le_opNorm x)).2 i).trans
          (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
      have h₂ : |f ((z,1)-P x)| ≤ ‖f‖*ε := by
        rw [← Real.norm_eq_abs]
        exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx' (norm_nonneg _))
      have hh := (abs_add_le _ _).trans (add_le_add h₁ h₂)
      rw [map_sub,add_sub_cancel] at hh
      exact hi.symm.le.trans hh
    have hc : IsClosed {ε : ℝ | (1:ℝ) ≤ ‖T‖*(1+ε)+‖f‖*ε} :=
      isClosed_le continuous_const (by fun_prop)
    have hsub : Ioi (0:ℝ) ⊆ {ε : ℝ | (1:ℝ) ≤ ‖T‖*(1+ε)+‖f‖*ε} := fun ε hε => hn ε hε
    have hh := closure_minimal hsub hc (show (0:ℝ) ∈ closure (Ioi 0) by simp)
    simpa using hh
  apply radius_le_active (norming μ D q) hr.1
  · intro x hx
    change ‖R μ D q (C μ D q (A (P x)))‖ ≤ r
    rw [R_C]
    exact (hs x hx).1
  intro j x hx hj
  change |q j (A (P x))| ≤ r
  apply (hs x hx).2
  rw [hP]
  exact hj

/-- The finite test includes a fallback value 1 when all rows are redundant. -/
def rankValues (h : ℕ) : Set ℝ :=
  insert 1 ((fun p : Data J Y => p.2.2) '' {p | RankData D q h p})

omit [Nontrivial Y] in
theorem compact_rankValues (h : ℕ) : IsCompact (rankValues D q h) :=
  ((compact_rankData D q h).image
    (show Continuous (fun p : Data J Y => p.2.2) by fun_prop)).insert 1

theorem realize_rankValue (hh : 1 ≤ h) {c : ℝ} (hv : c ∈ rankValues D q h) :
    ∃ T : MeanGraph μ D q →L[ℝ] MeanGraph μ D q, RankCut h T ∧
      LinearMap.range T.toLinearMap ≤ LinearMap.range (C μ D q).toLinearMap ∧
      ‖T‖ = 1 ∧ radius T ≤ c := by
  rcases hv with rfl | ⟨⟨z,A,c⟩,hp,rfl⟩
  · obtain ⟨T,hT,hR,ht⟩ := constant_rank_one μ D q
    have hr := hT.one (norm_ne_zero_iff.mp (ht.trans_ne one_ne_zero))
    exact ⟨T,(rankCut_iff _ _).mpr
      ⟨Module.finite_of_finrank_pos (zero_lt_one.trans_eq hr.symm),hr.trans_le hh⟩,
      hR,ht,(radius_le _).trans_eq ht⟩
  obtain ⟨T,hT,hR,hn,ht⟩ := transfer_rankData μ D q hp
  obtain ⟨S,_,hle,hs,hv⟩ := normalize (one:=false) T (fun e => Bool.noConfusion e) hn
  exact ⟨S,hT.of_le hle,hle.trans hR,hs,hv.trans ht⟩

/-- The same compact minimization problem computes the index for every
atomless compact base, at every positive rank cap. -/
theorem rankIndex_minimum (hh : 1 ≤ h) :
    IsLeast (rankValues D q h) (rankIndex (MeanGraph μ D q) h) := by
  constructor
  · rcases (rankIndex_range (E:=MeanGraph μ D q) hh).2.lt_or_eq with hv|hv
    · obtain ⟨z,A,hz⟩ := rankData_of_le μ D q hh hv le_rfl
      exact Or.inr ⟨(z,A,_),hz,rfl⟩
    exact Or.inl hv
  intro c hc
  obtain ⟨T,hT,_,ht,hv⟩ := realize_rankValue μ D q hh hc
  exact (rankIndex_le ht hT).trans hv

theorem rankIndex_attained (hh : 1 ≤ h) :
    ∃ T : MeanGraph μ D q →L[ℝ] MeanGraph μ D q,
      LinearMap.range T.toLinearMap ≤ LinearMap.range (C μ D q).toLinearMap ∧
      FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧
      finrank ℝ (LinearMap.range T.toLinearMap) ≤ min h (finrank ℝ Y) ∧
      ‖T‖ = 1 ∧ radius T = rankIndex (MeanGraph μ D q) h := by
  obtain ⟨T,hT,hR,ht,hv⟩ := realize_rankValue μ D q hh (rankIndex_minimum μ D q hh).1
  obtain ⟨hfd,hr⟩ := (rankCut_iff _ _).mp hT
  let _ : FiniteDimensional ℝ Y := FiniteDimensional.of_injective D.toLinearMap D.injective
  exact ⟨T,hR,hfd,le_min hr ((Submodule.finrank_mono hR).trans
    (C μ D q).toLinearMap.finrank_range_le),ht,le_antisymm hv (rankIndex_le ht hT)⟩

variable {M' : Type*} [TopologicalSpace M'] [CompactSpace M'] [T2Space M']
    [MeasurableSpace M'] [BorelSpace M'] (ν : Measure M') [IsProbabilityMeasure ν]
    [ν.OuterRegular] [NullSingletonClass ν]

theorem rankIndex_independent (hh : 1 ≤ h) :
    rankIndex (MeanGraph μ D q) h = rankIndex (MeanGraph ν D q) h :=
  (rankIndex_minimum μ D q hh).unique (rankIndex_minimum ν D q hh)

#print axioms compact_rankValues
#print axioms rankIndex_minimum
#print axioms rankIndex_attained
#print axioms rankIndex_independent
end Winter.Numerical.MeanGraph
