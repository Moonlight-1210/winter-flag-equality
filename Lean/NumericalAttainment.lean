import NumericalCompact
import NumericalSplitClosed

/-!
Attainment of the ordinary and rank-one numerical indices by operators
with range in the space of constant outputs. The operators need not
attain their norms on any single unit vector.
-/
noncomputable section
open Set MeasureTheory Module
namespace Winter.Numerical.MeanGraph
set_option backward.isDefEq.respectTransparency false

variable {M I J Y : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    [μ.OuterRegular] [NullSingletonClass μ] [Fintype J] [Fintype I]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Y →ₗᵢ[ℝ] (J → ℝ)) (q : I → StrongDual ℝ Y)

/-- At an endpoint use the support evaluation in the unused slot,
and allow a norm excess tending to zero in the witnesses. -/
theorem decode_closed (z : Y) (hz : ‖z‖ ≤ 1) (hz' : ∀ i, |q i z| ≤ 1) :
    ∃ P : MeanGraph μ D q →L[ℝ] Y × (J → ℝ),
      (∀ x, (P x).1 = L μ D q x) ∧
      (∀ x, ‖x‖ ≤ 1 → Feasible D q z (P x) ∧
        ∀ j, |D (P x).1 j| = 1 → (P x).2 j = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ x, ‖x‖ ≤ 1+ε ∧ ‖(z,1) - P x‖ ≤ ε := by
  have hd (j : J) : |D z j| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (D z) j).trans ((D.norm_map z).le.trans hz)
  choose p hp hm hs he using fun j => split_closed μ (hd j)
  let a : ℝ × ℝ →L[ℝ] ℝ :=
    (1/2:ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
  let P := (L μ D q).prod (ContinuousLinearMap.pi (fun j =>
    (a.comp (p j)).comp ((ContinuousLinearMap.proj j).comp (R μ D q))))
  have pe (x) (j) :
      (P x).2 j = 1/2 * ((p j (R μ D q x j)).1 - (p j (R μ D q x j)).2) := rfl
  refine ⟨P,fun _ => rfl,?_,?_⟩
  · intro x hx
    have hn := (norming μ D q x _).mp hx
    refine ⟨⟨hn.2,?_⟩,?_⟩
    case refine_2 =>
      intro j hj
      have hk : D (P x).1 j = mean μ (R μ D q x j) := congrFun (coordinates μ D q x).1 j
      rw [hk] at hj
      rw [pe,hs j _ ((norm_le_pi_norm (R μ D q x) j).trans hn.1) hj,sub_self,mul_zero]
    intro j
    let u := p j (R μ D q x j)
    have hu : ‖u‖ ≤ 1 := (hp j _).trans ((norm_le_pi_norm (R μ D q x) j).trans hn.1)
    have ht : D (P x).1 j = (1 + D z j)/2 * u.1 + (1 - D z j)/2 * u.2 :=
      (congrFun (coordinates μ D q x).1 j).trans (hm j _).symm
    rw [ht,pe]
    change |(1 + D z j)/2 * u.1 + (1 - D z j)/2 * u.2 +
      (1 - D z j) * (1/2 * (u.1-u.2))| ≤ 1 ∧
      |(1 + D z j)/2 * u.1 + (1 - D z j)/2 * u.2 +
      (-1 - D z j) * (1/2 * (u.1-u.2))| ≤ 1
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hu
    rw [show (1 + D z j)/2 * u.1 + (1 - D z j)/2 * u.2 +
      (1 - D z j) * (1/2 * (u.1-u.2)) = u.1 by ring,
      show (1 + D z j)/2 * u.1 + (1 - D z j)/2 * u.2 +
      (-1 - D z j) * (1/2 * (u.1-u.2)) = u.2 by ring]
    exact hu
  intro ε hε
  choose b hb hb' hb'' using fun j => he j ε hε
  let x := pack μ D q z b hb'
  have hx : ‖x‖ ≤ 1+ε := (norming μ D q x _).mpr
    ⟨(pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 1+ε)).mpr hb,
      fun i => (hz' i).trans (le_add_of_nonneg_right hε.le)⟩
  refine ⟨x,hx,?_⟩
  have hn : 0 ≤ ε := hε.le
  rw [Prod.norm_def,max_le_iff]
  constructor
  · change ‖z-z‖ ≤ _
    rw [sub_self,norm_zero]
    exact hn
  apply (pi_norm_le_iff_of_nonneg hn).mpr
  intro j
  change ‖1 - (P x).2 j‖ ≤ _
  rw [pe,Real.norm_eq_abs]
  change |1 - 1/2 * ((p j (b j)).1 - (p j (b j)).2)| ≤ _
  have hh := hb'' j
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  change |(p j (b j)).1 - 1| ≤ ε ∧ |(p j (b j)).2 - -1| ≤ ε at hh
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hh.1,abs_le.mp hh.2]

theorem transfer_closed {one : Bool} {z : Y} {A : Y × (J → ℝ) →L[ℝ] Y} {r : ℝ}
    (h : CompactData D q one (z,A,r)) :
    ∃ T : MeanGraph μ D q →L[ℝ] MeanGraph μ D q, RankTest one T ∧
      LinearMap.range T.toLinearMap ≤ LinearMap.range (C μ D q).toLinearMap ∧
      1 ≤ ‖T‖ ∧ radius T ≤ r := by
  obtain ⟨hz,hz',_,hr,hA,⟨i,hi⟩,had⟩ := h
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

section Normalize
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalize {one : Bool} (T : E →L[ℝ] E) (ht : RankTest one T) (hn : 1 ≤ ‖T‖) :
    ∃ S : E →L[ℝ] E, RankTest one S ∧ LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap ∧
      ‖S‖ = 1 ∧ radius S ≤ radius T := by
  have hp := zero_lt_one.trans_le hn
  let S := ‖T‖⁻¹ • T
  refine ⟨S,?_,?_,?_,?_⟩
  · intro e
    obtain ⟨y,hy⟩ := ht e
    refine ⟨y,fun x => ?_⟩
    obtain ⟨a,ha⟩ := hy x
    exact ⟨‖T‖⁻¹*a,by rw [mul_smul,ha]; rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨‖T‖⁻¹ • x,map_smul T _ _⟩
  · exact (norm_smul_of_nonneg (inv_pos.mpr hp).le T).trans (inv_mul_cancel₀ hp.ne')
  apply Real.sSup_le _ (radius_nonneg T)
  rintro _ ⟨x,φ,hx,hφ,he,rfl⟩
  change |φ (‖T‖⁻¹ • T x)| ≤ _
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hn)).trans
    (value_le T hx hφ he)

end Normalize

omit [T2Space M] [μ.OuterRegular] [NullSingletonClass μ] in
theorem constant_rank_one [Nontrivial Y] :
    ∃ T : MeanGraph μ D q →L[ℝ] MeanGraph μ D q, RankTest true T ∧
      LinearMap.range T.toLinearMap ≤ LinearMap.range (C μ D q).toLinearMap ∧ ‖T‖ = 1 := by
  obtain ⟨y,hy⟩ := exists_norm_ne_zero Y
  let g := C μ D q y
  have hg : g ≠ 0 := by
    intro he
    have hh := congrArg (L μ D q) he
    unfold g at hh
    rw [LC,map_zero] at hh
    exact hy (by rw [hh,norm_zero])
  let u := ‖g‖⁻¹ • g
  have hu : ‖u‖ = 1 := (norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)) g).trans
    (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg))
  obtain ⟨f,hf,_⟩ := exists_dual_vector' ℝ u
  let T := f.smulRight u
  have ht : ‖T‖ = 1 := by
    unfold T
    rw [ContinuousLinearMap.norm_smulRight_apply,hf,hu,one_mul]
  refine ⟨T,fun _ => ⟨u,fun x => ⟨f x,rfl⟩⟩,?_,ht⟩
  rintro _ ⟨x,rfl⟩
  refine ⟨f x • ‖g‖⁻¹ • y,?_⟩
  change C μ D q (f x • ‖g‖⁻¹ • y) = f x • ‖g‖⁻¹ • C μ D q y
  rw [map_smul,map_smul]

theorem attain [Nontrivial Y] {one : Bool} {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hf : ∀ r ∈ Ioo c 1, ¬ FiniteBound D q one r) :
    ∃ T : MeanGraph μ D q →L[ℝ] MeanGraph μ D q, RankTest one T ∧
      LinearMap.range T.toLinearMap ≤ LinearMap.range (C μ D q).toLinearMap ∧
      ‖T‖ = 1 ∧ radius T ≤ c := by
  rcases hc'.lt_or_eq with h|h
  · obtain ⟨z,A,ha⟩ := compact_witness D q hc h hf
    obtain ⟨T,ht,hcT,hn,hv⟩ := transfer_closed μ D q ha
    obtain ⟨S,hs,hst,hs',hs''⟩ := normalize T ht hn
    exact ⟨S,hs,hst.trans hcT,hs',hs''.trans hv⟩
  obtain ⟨T,ht,hcT,hn⟩ := constant_rank_one μ D q
  exact ⟨T,fun _ => ht rfl,hcT,hn,(radius_le _).trans_eq (hn.trans h.symm)⟩

/-- A norm-one operator with constant output attains the numerical
index. In particular its rank is no larger than the mean dimension. -/
theorem index_attained [Nontrivial Y] :
    ∃ T : MeanGraph μ D q →L[ℝ] MeanGraph μ D q,
      LinearMap.range T.toLinearMap ≤ LinearMap.range (C μ D q).toLinearMap ∧
      FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧
      finrank ℝ (LinearMap.range T.toLinearMap) ≤ finrank ℝ Y ∧
      ‖T‖ = 1 ∧ radius T = index (MeanGraph μ D q) := by
  have hs := index_nonneg (MeanGraph μ D q)
  have hf : ∀ r ∈ Ioo (index (MeanGraph μ D q)) 1, ¬ FiniteBound D q false r :=
    fun r hr h => hr.1.not_ge ((index_finite μ D q (hs.trans hr.1.le) hr.2.le).mpr h)
  obtain ⟨T,_,hT,hn,hv⟩ := attain μ D q hs index_le_one hf
  let _ : FiniteDimensional ℝ Y := FiniteDimensional.of_injective D.toLinearMap D.injective
  exact ⟨T,hT,Submodule.finiteDimensional_of_le hT,
    (Submodule.finrank_mono hT).trans (C μ D q).toLinearMap.finrank_range_le,
    hn,le_antisymm hv (index_le _ hn)⟩

theorem rank_one_index_attained [Nontrivial Y] :
    ∃ T : MeanGraph μ D q →L[ℝ] MeanGraph μ D q,
      LinearMap.range T.toLinearMap ≤ LinearMap.range (C μ D q).toLinearMap ∧
      finrank ℝ (LinearMap.range T.toLinearMap) = 1 ∧
      ‖T‖ = 1 ∧ radius T = rankOneIndex (MeanGraph μ D q) := by
  obtain ⟨hs,hu⟩ := rankOne_limits (MeanGraph μ D q)
  have hf : ∀ r ∈ Ioo (rankOneIndex (MeanGraph μ D q)) 1, ¬ FiniteBound D q true r :=
    fun r hr h => hr.1.not_ge ((rankOneIndex_finite μ D q (hs.trans hr.1.le) hr.2.le).mpr h)
  obtain ⟨T,ht,hT,hn,hv⟩ := attain μ D q hs hu hf
  have hm := rankOne_mul_norm (le_refl (rankOneIndex (MeanGraph μ D q))) T ht
  rw [hn,mul_one] at hm
  exact ⟨T,hT,ht.one (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)),hn,le_antisymm hv hm⟩

#print axioms decode_closed
#print axioms transfer_closed
#print axioms attain
#print axioms index_attained
#print axioms rank_one_index_attained
end Winter.Numerical.MeanGraph
