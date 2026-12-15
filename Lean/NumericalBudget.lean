import NumericalMeanGraph
import NumericalGraph

/-!
An exact numerical index criterion for mean graphs. If the sum of
the excess norms of the scalar observations is at most one, the
reciprocal largest norm is attained by a rank-one operator.
-/
noncomputable section
open Set MeasureTheory Module
namespace Winter.Numerical.MeanGraph
set_option backward.isDefEq.respectTransparency false

variable {M I J Y : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    [μ.WeaklyRegular] [NullSingletonClass μ] [Fintype J] [Fintype I]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Y →ₗᵢ[ℝ] (J → ℝ)) (q : I → StrongDual ℝ Y)

theorem dominate_row (u : StrongDual ℝ Y) :
    ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ ‖u‖ ∧
      ∀ y, |u y| ≤ ∑ j, w j * |D y j| := by
  classical
  let e := D.equivRange
  let v := u.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨g,hg,hgn⟩ := exists_extension_norm_eq _ v
  have hn : ‖v‖ ≤ ‖u‖ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    intro y hy
    change ‖u (e.symm y)‖ ≤ _
    exact (u.le_opNorm _).trans_eq (by rw [e.symm.norm_map,hy,mul_one])
  let a (j : J) := g (Pi.single j 1)
  have rep (z : J → ℝ) : g z = ∑ j, a j * z j := by
    have hz : z = ∑ j, z j • (Pi.single j 1 : J → ℝ) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      g z = g (∑ j, z j • (Pi.single j 1 : J → ℝ)) := congrArg g hz
      _ = _ := by simp [a,map_sum,mul_comm]
  refine ⟨fun j => |a j|,fun j => abs_nonneg _,?_,?_⟩
  · let z (j : J) : ℝ := if a j < 0 then -1 else 1
    have hz : ‖z‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro j
      unfold z
      split <;> norm_num
    have he : g z = ∑ j, |a j| := by
      rw [rep]
      apply Finset.sum_congr rfl
      intro j _
      unfold z
      split
      · next h => simp [abs_of_neg h]
      next h => simp [abs_of_nonneg (le_of_not_gt h)]
    rw [← he]
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact (g.le_opNorm z).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hz).trans (hgn.le.trans hn))
  intro y
  have he : g (D y) = u y := by
    change g (e y) = _
    rw [hg]
    change u (e.symm (e y)) = _
    rw [e.symm_apply_apply]
  rw [← he,rep]
  simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => a j * D y j) Finset.univ

theorem dominate_rows [Nonempty J] (b : I → ℝ) (hb : ∀ i, 1 ≤ b i)
    (hq : ∀ i, ‖q i‖ ≤ b i) (hc : ∑ i, (b i - 1) ≤ 1) :
    ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      ∀ i y, (b i - 1) * |q i y| ≤ b i * ∑ j, w j * |D y j| := by
  classical
  choose a ha ha' he using fun i => dominate_row D (q i)
  let t (i : I) := (b i - 1) / b i
  have hp (i) : 0 < b i := zero_lt_one.trans_le (hb i)
  have ht (i) : 0 ≤ t i := div_nonneg (sub_nonneg.mpr (hb i)) (hp i).le
  let c (j : J) := ∑ i, t i * a i j
  have hcp (i j) : t i * a i j ≤ c j :=
    Finset.single_le_sum (f := fun i => t i * a i j)
      (fun k _ => mul_nonneg (ht k) (ha k j)) (Finset.mem_univ i)
  have hcs : ∑ j, c j ≤ 1 := by
    unfold c
    rw [Finset.sum_comm]
    apply le_trans _ hc
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left ((ha' i).trans (hq i)) (ht i)).trans_eq
    exact div_mul_cancel₀ _ (hp i).ne'
  let j₀ := Classical.arbitrary J
  let w (j) := c j + if j = j₀ then 1 - ∑ k, c k else 0
  have hw (j) : c j ≤ w j := by
    unfold w
    apply le_add_of_nonneg_right
    split
    · exact sub_nonneg.mpr hcs
    exact le_rfl
  refine ⟨w,fun j => (Finset.sum_nonneg (fun i _ => mul_nonneg (ht i) (ha i j))).trans
    (hw j),?_,?_⟩
  · simp [w,Finset.sum_add_distrib]
  intro i y
  calc
    _ = b i * (t i * |q i y|) := by rw [← mul_assoc,mul_div_cancel₀ _ (hp i).ne']
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (hp i).le
      apply (mul_le_mul_of_nonneg_left (he i y) (ht i)).trans
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((hcp i j).trans (hw j)) (abs_nonneg _)

/-- One balanced sign works simultaneously on all interval copies.
The norm is witnessed asymptotically by diagonal functions of mean zero. -/
theorem joint_observation (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) :
    ∃ f : StrongDual ℝ (MeanGraph μ D q), ‖f‖ = 1 ∧
      ∀ x, ‖x‖ ≤ 1 → |f x| + ∑ j, w j * |D (L μ D q x) j| ≤ 1 := by
  obtain ⟨σ,hσ⟩ := DensitySign.balanced μ
  let F := (σ * positiveSign).obs μ
  have hF : ‖F‖ = 1 := (DensitySign.obs_norm μ _).trans probReal_univ
  have hgap (b : C(M,ℝ)) (hb : ‖b‖ ≤ 1) : |F b| + |mean μ b| ≤ 1 :=
    (DensitySign.obs_gap μ positiveSign σ hσ hb).trans_eq probReal_univ
  let f : StrongDual ℝ (MeanGraph μ D q) :=
    ∑ j, w j • F.comp ((ContinuousLinearMap.proj j).comp (R μ D q))
  have hfe (x) : f x = ∑ j, w j * F (R μ D q x j) := by
    unfold f
    rw [sum_apply]
    rfl
  have hg (x) (hx : ‖x‖ ≤ 1) : |f x| + ∑ j, w j * |D (L μ D q x) j| ≤ 1 := by
    rw [hfe,(coordinates μ D q x).1]
    apply le_trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
    rw [← Finset.sum_add_distrib]
    apply le_trans _ hs.le
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,abs_of_nonneg (hw j),← mul_add]
    apply mul_le_of_le_one_right (hw j)
    exact hgap _ ((norm_le_pi_norm (R μ D q x) j).trans (((norming μ D q _ _).mp hx).1))
  refine ⟨f,le_antisymm ?_ ?_,hg⟩
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro x hx
    rw [Real.norm_eq_abs]
    apply le_trans _ (hg x hx.le)
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (abs_nonneg _)))
  by_contra! hl
  have h1 : ‖(1:C(M,ℝ))‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr
    (fun _ => by simp)
  have hzero : F 1 = 0 := by
    have h := hgap _ h1
    rw [mean_one,abs_one] at h
    exact abs_nonpos_iff.mp (by linarith)
  obtain ⟨b,hb,hb'⟩ := F.exists_lt_apply_of_lt_opNorm
    (r := (1 + ‖f‖)/2) (by linarith)
  rw [Real.norm_eq_abs] at hb'
  let c := b - mean μ b • (1:C(M,ℝ))
  have hc : mean μ c = 0 := by simp [c,mean_one]
  have hc' : ‖c‖ ≤ 1 + |mean μ b| := by
    apply (norm_sub_le _ _).trans
    apply add_le_add hb.le
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  let x := pack μ D q 0 (fun _ => c) (by intro j; simp [hc])
  have hxn : ‖x‖ ≤ ‖c‖ := by
    apply (norming μ D q _ _).mpr
    constructor
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ => le_rfl)
    intro i
    change |q i 0| ≤ _
    rw [map_zero,abs_zero]
    exact norm_nonneg _
  have hfx : f x = F b := by
    rw [hfe]
    change ∑ j, w j * F c = _
    rw [← Finset.sum_mul,hs,one_mul]
    simp [c,hzero]
  have hfb : ‖f x‖ ≤ ‖f‖ + |mean μ b| := by
    calc
      _ ≤ ‖f‖ * (1 + |mean μ b|) :=
        (f.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hxn.trans hc') (norm_nonneg _))
      _ ≤ _ := by
        rw [mul_add,mul_one]
        exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hl.le)
  rw [hfx,Real.norm_eq_abs] at hfb
  linarith [hgap b hb.le]

theorem lower_of_rows [Nontrivial Y] (B : ℝ) (hB : 1 ≤ B)
    (hq : ∀ i, ‖q i‖ ≤ B) : B⁻¹ ≤ index (MeanGraph μ D q) := by
  apply lower_index
  intro T hT
  have hv := radius_nonneg T
  have h : ‖T‖ ≤ B * radius T := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg (zero_le_one.trans hB) hv)
    intro x hx
    have h₀ : ‖R μ D q (T x)‖ ≤ radius T := by
      have h₁ := ((R μ D q).comp T).le_opNorm x
      rw [hx,mul_one] at h₁
      exact h₁.trans (base μ D q T)
    apply (norming μ D q _ _).mpr
    refine ⟨h₀.trans (le_mul_of_one_le_left hv hB),?_⟩
    intro i
    rw [Q_apply,← Real.norm_eq_abs]
    exact ((q i).le_opNorm _).trans (mul_le_mul (hq i) ((norm_L_le μ D q _).trans h₀)
      (norm_nonneg _) (zero_le_one.trans hB))
  rw [hT,mul_comm] at h
  exact (inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le hB)).mpr h

/-- The numbers bᵢ are upper bounds, so equality of the individual
norms only needs to be checked for a single maximizing row. -/
theorem budget_exact [Nonempty J] [Nontrivial Y] (b : I → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (hb : ∀ i, 1 ≤ b i) (hb' : ∀ i, b i ≤ B) (hq : ∀ i, ‖q i‖ ≤ b i)
    (hc : ∑ i, (b i - 1) ≤ 1)
    (he : ∃ y, ‖y‖ ≤ 1 ∧ ∃ i, |q i y| = B) :
    index (MeanGraph μ D q) = B⁻¹ ∧ rankOneIndex (MeanGraph μ D q) = B⁻¹ ∧
      B⁻¹ ∈ rankOneTests (MeanGraph μ D q) := by
  obtain ⟨w,hw,hs,he'⟩ := dominate_rows D q b hb hq hc
  obtain ⟨f,hf,hgap⟩ := joint_observation μ D q w hw hs
  have hp := zero_lt_one.trans_le hB
  have hi := (inv_pos.mpr hp).le
  have hlo := lower_of_rows μ D q B hB (fun i => (hq i).trans (hb' i))
  obtain ⟨y,hy,i₀,hi₀⟩ := he
  have hyq (i) : |q i y| ≤ b i := by
    rw [← Real.norm_eq_abs]
    exact ((q i).le_opNorm y).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans (hq i))
  let g := B⁻¹ • C μ D q y
  have hg : ‖R μ D q g‖ ≤ B⁻¹ := by
    unfold g
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hi,R_C]
    exact mul_le_of_le_one_right hi hy
  have hgq (i) : |Q μ D q i g| = B⁻¹ * |q i y| := by
    unfold g
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg hi,Q_apply,LC]
  have hn := norming μ D q
  have hg' : ‖g‖ = 1 := by
    apply le_antisymm
    · refine (hn _ _).mpr ⟨hg.trans (inv_le_one_of_one_le₀ hB),fun i => ?_⟩
      rw [hgq]
      exact (mul_le_mul_of_nonneg_left ((hyq i).trans (hb' i)) hi).trans_eq (inv_mul_cancel₀ hp.ne')
    have hh := ((hn g ‖g‖).mp le_rfl).2 i₀
    rw [hgq,hi₀,inv_mul_cancel₀ hp.ne'] at hh
    exact hh
  let T := f.smulRight g
  have hT : ‖T‖ = 1 := by
    unfold T
    rw [ContinuousLinearMap.norm_smulRight_apply,hf,hg',one_mul]
  have hT' : radius T ≤ B⁻¹ := by
    apply radius_le_active hn hi
    · intro x hx
      unfold T
      rw [ContinuousLinearMap.smulRight_apply,map_smul,norm_smul]
      have hfx : ‖f x‖ ≤ 1 := (f.le_opNorm x).trans (by rw [hf,one_mul]; exact hx)
      exact (mul_le_of_le_one_left (norm_nonneg _) hfx).trans hg
    intro i x hx hx'
    have hh := he' i (L μ D q x)
    rw [← Q_apply μ D q i x,hx',mul_one] at hh
    have hs' : |f x| * b i ≤ 1 := by
      linarith only [hh,mul_le_mul_of_nonneg_left (hgap x hx) (zero_le_one.trans (hb i))]
    unfold T
    rw [ContinuousLinearMap.smulRight_apply,map_smul,smul_eq_mul,abs_mul,hgq,mul_left_comm]
    exact mul_le_of_le_one_right hi
      ((mul_le_mul_of_nonneg_left (hyq i) (abs_nonneg _)).trans hs')
  have hh : B⁻¹ ∈ rankOneTests (MeanGraph μ D q) := by
    refine ⟨T,hT,?_,le_antisymm (hlo.trans (index_le _ hT)) hT'⟩
    have hfn : f ≠ 0 := by
      intro h
      have hu : ‖f‖ ≤ 0 := by
        apply f.opNorm_le_bound le_rfl
        intro x
        rw [h]
        change ‖(0:ℝ)‖ ≤ 0 * ‖x‖
        simp
      linarith
    have hgn : g ≠ 0 := norm_ne_zero_iff.mp (hg'.trans_ne one_ne_zero)
    unfold T
    rw [ContinuousLinearMap.range_smulRight_apply hfn,finrank_span_singleton hgn]
  have hm : index (MeanGraph μ D q) ≤ rankOneIndex (MeanGraph μ D q) := by
    refine le_csInf ⟨_,hh⟩ ?_
    rintro _ ⟨S,hS,_,rfl⟩
    exact index_le S hS
  have hu : rankOneIndex (MeanGraph μ D q) ≤ B⁻¹ := by
    refine csInf_le ⟨0,?_⟩ hh
    rintro _ ⟨S,_,_,rfl⟩
    exact radius_nonneg S
  exact ⟨le_antisymm (hm.trans hu) hlo,le_antisymm hu (hlo.trans hm),hh⟩

#print axioms dominate_row
#print axioms dominate_rows
#print axioms joint_observation
#print axioms lower_of_rows
#print axioms budget_exact
end Winter.Numerical.MeanGraph
