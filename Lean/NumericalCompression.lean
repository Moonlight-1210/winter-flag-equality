import NumericalMeanGraph
import NumericalSplitMean
import NumericalContinuity
import NumericalGraph

/-!
Finite-dimensional tests for the numerical index of a mean graph.
The parameter lies in the open base ball, so the two sampling weights
are positive. Only the test vector (z,1) is needed.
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

def Feasible (z : Y) (w : Y × (J → ℝ)) : Prop :=
  (∀ i, |q i w.1| ≤ 1) ∧
  ∀ j, |D w.1 j + (1 - D z j) * w.2 j| ≤ 1 ∧ |D w.1 j + (-1 - D z j) * w.2 j| ≤ 1

def Admissible (z : Y) (A : Y × (J → ℝ) →L[ℝ] Y) (r : ℝ) : Prop :=
  ∀ w, Feasible D q z w →
    ‖A w‖ ≤ r ∧ ∀ i, |q i w.1| = 1 → |q i (A w)| ≤ r

omit [T2Space M] [μ.OuterRegular] [NullSingletonClass μ] [Fintype I] in
theorem ext_coords (x y : MeanGraph μ D q) (h : L μ D q x = L μ D q y)
    (h' : R μ D q x = R μ D q y) : x = y := by
  apply Subtype.ext
  refine Prod.ext h (Prod.ext h' ?_)
  rw [(coordinates μ D q x).2,(coordinates μ D q y).2]
  funext i
  rw [Q_apply,Q_apply,h]

def line (x : MeanGraph μ D q) (w : Y × (J → ℝ)) (j : J) : C(M,ℝ) :=
  ContinuousMap.const M (D w.1 j) + w.2 j •
    (R μ D q x j - ContinuousMap.const M (D (L μ D q x) j))

omit [T2Space M] [μ.OuterRegular] [NullSingletonClass μ] [Fintype I] in
theorem line_mean (x : MeanGraph μ D q) (w : Y × (J → ℝ)) (j : J) :
    mean μ (line μ D q x w j) = D w.1 j := by
  have h : mean μ (R μ D q x j) = D (L μ D q x) j := congrFun (coordinates μ D q x).1.symm j
  simp [line,map_add,map_smul,map_sub,mean_const,h]

def encode (x : MeanGraph μ D q) : Y × (J → ℝ) →L[ℝ] MeanGraph μ D q := by
  letI : FiniteDimensional ℝ Y := FiniteDimensional.of_injective D.toLinearMap D.injective
  exact LinearMap.toContinuousLinearMap {
    toFun := fun w => pack μ D q w.1 (line μ D q x w) (line_mean μ D q x w)
    map_add' := by
      intro w w'
      apply ext_coords μ D q
      · rfl
      change line μ D q x (w+w') = line μ D q x w + line μ D q x w'
      ext j t
      simp [line]
      ring
    map_smul' := by
      intro c w
      apply ext_coords μ D q
      · rfl
      change line μ D q x (c • w) = c • line μ D q x w
      ext j t
      simp [line]
      ring }

omit [T2Space M] [μ.OuterRegular] [NullSingletonClass μ] [Fintype I] in
theorem encode_self (x : MeanGraph μ D q) :
    encode μ D q x (L μ D q x,1) = x := by
  apply ext_coords μ D q
  · rfl
  change line μ D q x (L μ D q x,1) = R μ D q x
  ext j t
  simp [line]

private theorem scalar_bound {a d m t : ℝ} (ht : |t| ≤ 1)
    (h : |a + (1-m)*d| ≤ 1 ∧ |a + (-1-m)*d| ≤ 1) : |a + (t-m)*d| ≤ 1 := by
  have hp : 0 ≤ (1+t)/2 := by linarith [abs_le.mp ht]
  have hn : 0 ≤ (1-t)/2 := by linarith [abs_le.mp ht]
  rw [show a + (t-m)*d = (1+t)/2*(a+(1-m)*d)+(1-t)/2*(a+(-1-m)*d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hn]
  linarith [mul_le_of_le_one_right hp h.1,mul_le_of_le_one_right hn h.2]

omit [T2Space M] [μ.OuterRegular] [NullSingletonClass μ] in
theorem encode_bound (x : MeanGraph μ D q) (hx : ‖x‖ ≤ 1)
    (w) (hw : Feasible D q (L μ D q x) w) : ‖encode μ D q x w‖ ≤ 1 := by
  apply (norming μ D q _ _).mpr
  refine ⟨?_,hw.1⟩
  change ‖line μ D q x w‖ ≤ 1
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro t
  have ht : |R μ D q x j t| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans
      ((norm_le_pi_norm (R μ D q x) j).trans (((norming μ D q x _).mp hx).1))
  rw [Real.norm_eq_abs]
  simpa [line,mul_comm] using scalar_bound ht (hw.2 j)

/-- Two conditional means per copy give the finite-dimensional
projection. The density statement only needs one distinguished pair. -/
theorem decode (z : Y) (hz : ‖z‖ < 1) (hz' : ∀ i, |q i z| ≤ 1) :
    ∃ P : MeanGraph μ D q →L[ℝ] Y × (J → ℝ),
      (∀ x, (P x).1 = L μ D q x) ∧
      (∀ x, ‖x‖ ≤ 1 → Feasible D q z (P x)) ∧
      (z,(1:J → ℝ)) ∈ closure (P '' {x | ‖x‖ ≤ 1}) := by
  have hd (j : J) : |D z j| < 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (D z) j).trans_lt ((D.norm_map z).trans_lt hz)
  choose p hp hm he using fun j => split_mean μ (hd j)
  let a : ℝ × ℝ →L[ℝ] ℝ :=
    (1/2:ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
  let P := (L μ D q).prod (ContinuousLinearMap.pi (fun j =>
    (a.comp (p j)).comp ((ContinuousLinearMap.proj j).comp (R μ D q))))
  have pe (x) (j) :
      (P x).2 j = 1/2 * ((p j (R μ D q x j)).1 - (p j (R μ D q x j)).2) := rfl
  refine ⟨P,fun _ => rfl,?_,?_⟩
  · intro x hx
    have hn := (norming μ D q x _).mp hx
    refine ⟨hn.2,?_⟩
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
  rw [Metric.mem_closure_iff]
  intro ε hε
  choose b hb hb' hb'' using fun j => he j (ε/2) (by linarith)
  let x := pack μ D q z b hb'
  have hx : ‖x‖ ≤ 1 := (norming μ D q x _).mpr
    ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr hb,hz'⟩
  refine ⟨P x,⟨x,hx,rfl⟩,?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (show ε/2 < ε by linarith)
  have hn : 0 ≤ ε/2 := by linarith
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
  change |(p j (b j)).1 - 1| ≤ ε/2 ∧ |(p j (b j)).2 - -1| ≤ ε/2 at hh
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hh.1,abs_le.mp hh.2]

section Rank
variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A uniform way to include or omit the rank-one restriction. -/
def RankTest (one : Bool) (A : E →L[ℝ] F) : Prop :=
  one = true → ∃ y : F, ∀ x, ∃ c : ℝ, c • y = A x

theorem RankTest.comp {one : Bool} {A : E →L[ℝ] F} (h : RankTest one A)
    (U : F →L[ℝ] G) (V : H →L[ℝ] E) : RankTest one (U.comp (A.comp V)) := by
  intro he
  obtain ⟨y,hy⟩ := h he
  refine ⟨U y,fun x => ?_⟩
  obtain ⟨c,hc⟩ := hy (V x)
  exact ⟨c,by rw [← map_smul,hc]; rfl⟩

theorem rankTest_of_one {A : E →L[ℝ] F}
    (ha : finrank ℝ (LinearMap.range A.toLinearMap) = 1) : RankTest true A := by
  intro _
  obtain ⟨y,_,hy⟩ := finrank_eq_one_iff'.mp ha
  refine ⟨y,fun x => ?_⟩
  obtain ⟨c,hc⟩ := hy ⟨A x,x,rfl⟩
  exact ⟨c,congrArg Subtype.val hc⟩

theorem RankTest.one {A : E →L[ℝ] F} (h : RankTest true A) (ha : A ≠ 0) :
    finrank ℝ (LinearMap.range A.toLinearMap) = 1 := by
  obtain ⟨y,hy⟩ := h rfl
  have hn : ∃ x, A x ≠ 0 := by
    by_contra! he
    exact ha (ContinuousLinearMap.ext fun x => he x)
  obtain ⟨x,hx⟩ := hn
  obtain ⟨c,hc⟩ := hy x
  have hc' : c ≠ 0 := by intro h; rw [h,zero_smul] at hc; exact hx hc.symm
  have hy' : y ≠ 0 := by intro h; rw [h,smul_zero] at hc; exact hx hc.symm
  have hm : y ∈ LinearMap.range A.toLinearMap := by
    refine ⟨c⁻¹ • x,?_⟩
    change A (c⁻¹ • x) = _
    rw [map_smul,← hc,inv_smul_smul₀ hc']
  apply finrank_eq_one_iff'.mpr
  refine ⟨⟨y,hm⟩,fun he => hy' (congrArg Subtype.val he),?_⟩
  rintro ⟨z,x',rfl⟩
  obtain ⟨a,ha⟩ := hy x'
  exact ⟨a,Subtype.ext ha⟩

end Rank

/-- A condition involving only the mean space and two real samples
per copy. Neither functions on M nor measures enter its statement. -/
def FiniteBound (one : Bool) (c : ℝ) : Prop :=
  ∀ z : Y, ‖z‖ < 1 → (∀ i, |q i z| ≤ 1) →
  ∀ A : Y × (J → ℝ) →L[ℝ] Y, RankTest one A →
  ∀ r : ℝ, 0 ≤ r → Admissible D q z A r → ∀ i, c * |q i (A (z,1))| ≤ r

theorem finiteBound_of_operators {one : Bool} {c : ℝ} (hc : 0 ≤ c)
    (hop : ∀ T : MeanGraph μ D q →L[ℝ] MeanGraph μ D q, RankTest one T →
      LinearMap.range T.toLinearMap ≤ LinearMap.range (C μ D q).toLinearMap →
      c * ‖T‖ ≤ radius T) : FiniteBound D q one c := by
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

theorem operators_of_finiteBound {one : Bool} {c : ℝ} (hc : c ≤ 1)
    (h : FiniteBound D q one c) (T : MeanGraph μ D q →L[ℝ] MeanGraph μ D q)
    (hT : RankTest one T) (hn : ‖T‖ = 1) : c ≤ radius T := by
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

section UnitRank
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem rankOne_nonempty [Nontrivial E] : (rankOneTests E).Nonempty := by
  obtain ⟨v,hv⟩ := exists_norm_ne_zero E
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hv]
  obtain ⟨f,hf,_⟩ := exists_dual_vector' ℝ u
  let T := f.smulRight u
  have hn : ‖T‖ = 1 := by
    unfold T
    rw [ContinuousLinearMap.norm_smulRight_apply,hf,hu,one_mul]
  have ht : RankTest true T := fun _ => ⟨u,fun x => ⟨f x,rfl⟩⟩
  exact ⟨_,T,hn,ht.one (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)),rfl⟩

theorem rankOne_mul_norm {c : ℝ} (hc : c ≤ rankOneIndex E)
    (T : E →L[ℝ] E) (ht : RankTest true T) : c * ‖T‖ ≤ radius T := by
  by_cases h : T = 0
  · rw [h,norm_zero,mul_zero]
    exact radius_nonneg _
  have hp := norm_pos_iff.mpr h
  let S := ‖T‖⁻¹ • T
  have hs : ‖S‖ = 1 := by
    unfold S
    exact (norm_smul_of_nonneg (inv_pos.mpr hp).le T).trans (inv_mul_cancel₀ hp.ne')
  have hS : RankTest true S := by
    intro e
    obtain ⟨y,hy⟩ := ht e
    refine ⟨y,fun x => ?_⟩
    obtain ⟨a,ha⟩ := hy x
    exact ⟨‖T‖⁻¹*a,by rw [mul_smul,ha]; rfl⟩
  have hm : radius S ∈ rankOneTests E :=
    ⟨S,hs,hS.one (norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero)),rfl⟩
  have hb : BddBelow (rankOneTests E) := by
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

end UnitRank

theorem index_finite [Nontrivial Y] {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    c ≤ index (MeanGraph μ D q) ↔ FiniteBound D q false c := by
  constructor
  · intro h
    apply finiteBound_of_operators μ D q hc
    exact fun T _ _ => (mul_le_mul_of_nonneg_right h (norm_nonneg T)).trans (index_mul_norm T)
  intro h
  apply lower_index
  intro T ht
  exact operators_of_finiteBound μ D q hc' h T (fun e => Bool.noConfusion e) ht

theorem rankOneIndex_finite [Nontrivial Y] {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    c ≤ rankOneIndex (MeanGraph μ D q) ↔ FiniteBound D q true c := by
  constructor
  · intro h
    exact finiteBound_of_operators μ D q hc (fun T ht _ => rankOne_mul_norm h T ht)
  intro h
  apply le_csInf rankOne_nonempty
  rintro _ ⟨T,ht,hr,rfl⟩
  exact operators_of_finiteBound μ D q hc' h T (rankTest_of_one hr) ht

/-- Operators with range in the fixed space of constant functions
suffice to compute the index. -/
theorem constant_output_iff [Nontrivial Y] {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    c ≤ index (MeanGraph μ D q) ↔
      ∀ T : MeanGraph μ D q →L[ℝ] MeanGraph μ D q,
        LinearMap.range T.toLinearMap ≤ LinearMap.range (C μ D q).toLinearMap →
        c * ‖T‖ ≤ radius T := by
  constructor
  · exact fun h T _ => (mul_le_mul_of_nonneg_right h (norm_nonneg T)).trans (index_mul_norm T)
  intro h
  exact (index_finite μ D q hc hc').mpr
    (finiteBound_of_operators μ D q hc (fun T _ => h T))

theorem bounded_rank_iff [Nontrivial Y] {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    c ≤ index (MeanGraph μ D q) ↔
      ∀ T : MeanGraph μ D q →L[ℝ] MeanGraph μ D q,
        FiniteDimensional ℝ (LinearMap.range T.toLinearMap) →
        finrank ℝ (LinearMap.range T.toLinearMap) ≤ finrank ℝ Y →
        c * ‖T‖ ≤ radius T := by
  constructor
  · exact fun h T _ _ => (mul_le_mul_of_nonneg_right h (norm_nonneg T)).trans (index_mul_norm T)
  intro h
  let _ : FiniteDimensional ℝ Y := FiniteDimensional.of_injective D.toLinearMap D.injective
  apply (constant_output_iff μ D q hc hc').mpr
  intro T ht
  exact h T (Submodule.finiteDimensional_of_le ht)
    ((Submodule.finrank_mono ht).trans (C μ D q).toLinearMap.finrank_range_le)

variable {M' : Type*} [TopologicalSpace M'] [CompactSpace M'] [T2Space M']
    [MeasurableSpace M'] [BorelSpace M'] (ν : Measure M') [IsProbabilityMeasure ν]
    [ν.OuterRegular] [NullSingletonClass ν]

theorem index_independent [Nontrivial Y] :
    index (MeanGraph μ D q) = index (MeanGraph ν D q) :=
  le_antisymm
    ((index_finite ν D q (index_nonneg _) index_le_one).mpr
      ((index_finite μ D q (index_nonneg _) index_le_one).mp le_rfl))
    ((index_finite μ D q (index_nonneg _) index_le_one).mpr
      ((index_finite ν D q (index_nonneg _) index_le_one).mp le_rfl))

theorem rankOne_limits (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    0 ≤ rankOneIndex E ∧ rankOneIndex E ≤ 1 := by
  have h : ∀ r ∈ rankOneTests E, 0 ≤ r := by
    rintro _ ⟨T,_,_,rfl⟩
    exact radius_nonneg T
  refine ⟨le_csInf rankOne_nonempty h,?_⟩
  obtain ⟨r,hr⟩ := rankOne_nonempty (E := E)
  apply (csInf_le ⟨0,h⟩ hr).trans
  obtain ⟨T,hT,_,rfl⟩ := hr
  exact (radius_le _).trans_eq hT

theorem rankOne_independent [Nontrivial Y] :
    rankOneIndex (MeanGraph μ D q) = rankOneIndex (MeanGraph ν D q) := by
  obtain ⟨h,h'⟩ := rankOne_limits (MeanGraph μ D q)
  obtain ⟨k,k'⟩ := rankOne_limits (MeanGraph ν D q)
  exact le_antisymm
    ((rankOneIndex_finite ν D q h h').mpr ((rankOneIndex_finite μ D q h h').mp le_rfl))
    ((rankOneIndex_finite μ D q k k').mpr ((rankOneIndex_finite ν D q k k').mp le_rfl))

#print axioms encode_self
#print axioms encode_bound
#print axioms decode
#print axioms RankTest.one
#print axioms finiteBound_of_operators
#print axioms operators_of_finiteBound
#print axioms index_finite
#print axioms rankOneIndex_finite
#print axioms constant_output_iff
#print axioms bounded_rank_iff
#print axioms index_independent
#print axioms rankOne_independent
end Winter.Numerical.MeanGraph
