import NumericalSeparation
import NumericalAttainment

/-! Optimal rank-two operators attaining strictly smaller numerical
radius than every norm-one operator of rank one. -/
noncomputable section
open Set Module WithLp
namespace Winter.Numerical.Five
set_option backward.isDefEq.respectTransparency false

theorem strict_rank_one : 239/500 < rankOneIndex (Example 1) := by
  obtain ⟨T,_,hr,ht,he⟩ := MeanGraph.rank_one_index_attained U D (adjust 1)
  exact (mean_collinear_radius T ht (collinear_of_rank_one _ _ hr)).trans_eq he

private def injectAB : ℝ × ℝ →ₗ[ℝ] Y :=
  { toFun := fun z => pt z.1 z.2 0
    map_add' := by
      intro x y
      apply WithLp.ofLp_injective
      apply Prod.ext
      · rfl
      apply WithLp.ofLp_injective
      simp [pt]
    map_smul' := by
      intro c x
      apply WithLp.ofLp_injective
      apply Prod.ext
      · rfl
      apply WithLp.ofLp_injective
      simp [pt] }

private theorem rank_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (Q : Fin 5 → StrongDual ℝ E) (h : ¬ Collinear Q T)
    (g : ℝ × ℝ →ₗ[ℝ] E) (hg : ∀ x, ∃ z, g z = T x) :
    FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧
    finrank ℝ (LinearMap.range T.toLinearMap) = 2 := by
  have hm : LinearMap.range T.toLinearMap ≤ LinearMap.range g := by
    rintro _ ⟨x,rfl⟩
    exact hg x
  let hd := Submodule.finiteDimensional_of_le hm
  have hh := (Submodule.finrank_mono hm).trans g.finrank_range_le
  rw [Module.finrank_prod,Module.finrank_self] at hh
  refine ⟨hd,?_⟩
  by_contra! he
  have hl : finrank ℝ (LinearMap.range T.toLinearMap) ≤ 1 := by omega
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp hl
  apply h
  intro i _ x y
  obtain ⟨a,ha⟩ := hv ⟨T x,x,rfl⟩
  obtain ⟨b,hb⟩ := hv ⟨T y,y,rfl⟩
  have ha' : a • v.val = T x := congrArg Subtype.val ha
  have hb' : b • v.val = T y := congrArg Subtype.val hb
  rw [← ha',← hb',map_smul,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

theorem sequence_rank_two : ∃ T : SeqGraph q →L[ℝ] SeqGraph q,
    ‖T‖ = 1 ∧ radius T = index (SeqGraph q) ∧ (∀ x, T (T (T x)) = 0) ∧
    FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧
    finrank ℝ (LinearMap.range T.toLinearMap) = 2 := by
  let T := transfer q shift
  have ht : ‖T‖ = 1 := transfer_norm q shift (r := 28/59)
    (by norm_num) shift_base shift_image norm_one_witness
  refine ⟨T,ht,exact_radius.trans sequence_exact.symm,?_,?_⟩
  · intro x
    change SeqGraph.C q (shift (shift (shift (SeqGraph.L q x)))) = 0
    rw [shift_cube,map_zero]
  apply rank_two T (SeqGraph.Q q) _
    (((SeqGraph.C q).comp shift).toLinearMap.comp injectAB)
  · exact fun x => ⟨((SeqGraph.L q x).fst,(SeqGraph.L q x).snd.fst),rfl⟩
  intro hh
  have h := sequence_collinear_radius T ht hh
  unfold T at h
  rw [exact_radius] at h
  norm_num at h

theorem mean_rank_two : ∃ T : Example 1 →L[ℝ] Example 1,
    ‖T‖ = 1 ∧ radius T = index (Example 1) ∧ (∀ x, T (T (T x)) = 0) ∧
    FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧
    finrank ℝ (LinearMap.range T.toLinearMap) = 2 := by
  let L := MeanGraph.L U D (adjust 1)
  let R := MeanGraph.R U D (adjust 1)
  let C := MeanGraph.C U D (adjust 1)
  let T := MeanGraph.transfer U D (adjust 1) improved
  have hn := MeanGraph.norming U D (adjust 1)
  have ht : ‖T‖ = 1 := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
      intro x hx
      have hy := (MeanGraph.norm_L_le U D (adjust 1) x).trans ((hn _ _).mp hx.le).1
      apply (hn _ _).mpr
      refine ⟨?_,improved_image _ hy⟩
      change ‖R (C (improved (L x)))‖ ≤ 1
      unfold R C
      rw [MeanGraph.R_C]
      exact (improved_base _ hy).trans (by norm_num [exactK])
    obtain ⟨y,hy,hq,j,hj⟩ := improved_witness
    have hcy : ‖C y‖ ≤ 1 := (hn _ _).mpr ⟨by unfold C; rwa [MeanGraph.R_C],hq⟩
    have hh := ((hn _ _).mp (T.le_opNorm (C y))).2 j
    change |adjust 1 j (improved y)| ≤ _ at hh
    exact hj.symm.trans_le (hh.trans (mul_le_of_le_one_right (norm_nonneg _) hcy))
  have hv : radius T = index (Example 1) := by
    apply le_antisymm _ (index_le T ht)
    rw [exact_index_one]
    apply radius_le_active hn (by norm_num)
    · intro x hx
      change ‖R (C (improved (L x)))‖ ≤ _
      unfold R C
      rw [MeanGraph.R_C]
      exact improved_base _ ((MeanGraph.norm_L_le U D (adjust 1) x).trans ((hn _ _).mp hx).1)
    intro i x hx he
    obtain ⟨hr,hq⟩ := (hn _ _).mp hx
    exact improved_active i (L x) ((MeanGraph.norm_L_le U D (adjust 1) x).trans hr) hq he
  refine ⟨T,ht,hv,?_,?_⟩
  · intro x
    change C (corrected 0 (exactK*0)) = 0
    have hz : corrected 0 (exactK*0) = 0 := by simp [corrected,core,pt]
    rw [hz,map_zero]

  apply rank_two T (MeanGraph.Q U D (adjust 1)) _
    ((C.comp improved).toLinearMap.comp (injectAB.prod injectAB))
  · exact fun x => ⟨((L x).1.fst,(L x).1.snd.fst),rfl⟩
  intro hh
  have h := mean_collinear_radius T ht hh
  rw [hv,exact_index_one] at h
  norm_num at h

#print axioms strict_rank_one
#print axioms sequence_rank_two
#print axioms mean_rank_two
end Winter.Numerical.Five
