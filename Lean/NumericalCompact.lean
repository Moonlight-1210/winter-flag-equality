import NumericalCompression
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Compactifying the two-sample tests. At a saturated mean the sampling
difference is zero. On the remaining copies only strict inequalities
are needed, by shrinking the sampling differences and keeping the mean.
-/
noncomputable section
open Set MeasureTheory Module
namespace Winter.Numerical.MeanGraph
set_option backward.isDefEq.respectTransparency false

variable {I J Y : Type*} [Fintype J] [Fintype I]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Y →ₗᵢ[ℝ] (J → ℝ)) (q : I → StrongDual ℝ Y)

abbrev Data (J Y : Type*) [Fintype J] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  Y × (Y × (J → ℝ) →L[ℝ] Y) × ℝ

def StrictPair (z : Y) (w : Y × (J → ℝ)) : Prop :=
  (∀ i, |q i w.1| ≤ 1) ∧ ∀ j, |D w.1 j| ≤ 1 ∧
    (w.2 j ≠ 0 → |D w.1 j + (1-D z j)*w.2 j| < 1 ∧ |D w.1 j + (-1-D z j)*w.2 j| < 1)

def ClosedTests (z : Y) (A : Y × (J → ℝ) →L[ℝ] Y) (r : ℝ) : Prop :=
  ∀ w, StrictPair D q z w →
    ‖A w‖ ≤ r ∧ ∀ i, |q i w.1| = 1 → |q i (A w)| ≤ r

def Bound (q : I → StrongDual ℝ Y) := max 3 ‖ContinuousLinearMap.pi q‖

def CompactData (one : Bool) (p : Data J Y) : Prop :=
  ‖p.1‖ ≤ 1 ∧ (∀ i, |q i p.1| ≤ 1) ∧ ‖p.2.1‖ ≤ Bound q ∧
  p.2.2 ∈ Icc (0:ℝ) 1 ∧ RankTest one p.2.1 ∧
  (∃ i, |q i (p.2.1 (p.1,1))| = 1) ∧ ClosedTests D q p.1 p.2.1 p.2.2

section Rank
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ranktest_iff (one : Bool) (A : E →L[ℝ] F) :
    RankTest one A ↔ ∀ x y : E, ∀ f : StrongDual ℝ F,
      one = true → (f (A x)) • A y = (f (A y)) • A x := by
  constructor
  · intro h x y f he
    obtain ⟨u,hu⟩ := h he
    obtain ⟨a,ha⟩ := hu x
    obtain ⟨b,hb⟩ := hu y
    rw [← ha,← hb,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_smul,smul_smul]
    ring_nf
  intro h he
  by_cases hA : ∃ x, A x ≠ 0
  · obtain ⟨x,hx⟩ := hA
    obtain ⟨f,_,hf⟩ := exists_dual_vector ℝ (A x) (norm_ne_zero_iff.mpr hx)
    refine ⟨A x,fun y => ⟨(f (A x))⁻¹ * f (A y),?_⟩⟩
    rw [mul_smul,← h x y f he,inv_smul_smul₀ (hf.trans_ne (norm_ne_zero_iff.mpr hx))]
  push Not at hA
  exact ⟨0,fun x => ⟨0,by rw [hA,zero_smul]⟩⟩

theorem closed_ranktest (one : Bool) : IsClosed {A : E →L[ℝ] F | RankTest one A} := by
  simp only [ranktest_iff,ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  apply isClosed_iInter
  intro f
  apply isClosed_iInter
  intro _
  exact isClosed_eq (by fun_prop) (by fun_prop)

end Rank

theorem compact_data_closed (one : Bool) :
    IsClosed {p : Data J Y | CompactData D q one p} := by
  unfold CompactData ClosedTests
  simp only [ofPred_and,ofPred_forall,ofPred_exists]
  refine (isClosed_le (by fun_prop) continuous_const).inter ?_
  refine (isClosed_iInter (fun i => isClosed_le (by fun_prop) continuous_const)).inter ?_
  refine (isClosed_le (by fun_prop) continuous_const).inter ?_
  refine (isClosed_Icc.preimage (by fun_prop)).inter ?_
  refine ((closed_ranktest one).preimage (by fun_prop)).inter ?_
  refine (isClosed_iUnion_of_finite (fun i => isClosed_eq (by fun_prop) continuous_const)).inter ?_
  apply isClosed_iInter
  intro w
  apply isClosed_imp
  · unfold StrictPair
    simp only [ofPred_and,ofPred_forall]
    refine (isOpen_iInter_of_finite (fun i => by simp)).inter ?_
    apply isOpen_iInter_of_finite
    intro j
    refine (by simp : IsOpen {p : Data J Y | |D w.1 j| ≤ 1}).inter ?_
    apply isOpen_iInter_of_finite
    intro _
    exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
  rw [ofPred_and,ofPred_forall]
  refine (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun i => ?_)
  exact isClosed_imp (by simp) (isClosed_le (by fun_prop) (by fun_prop))

theorem compact_data (one : Bool) :
    IsCompact {p : Data J Y | CompactData D q one p} := by
  let _ : FiniteDimensional ℝ Y := FiniteDimensional.of_injective D.toLinearMap D.injective
  let _ : ProperSpace (Data J Y) := FiniteDimensional.proper ℝ _
  apply (isCompact_closedBall (0 : Data J Y) (Bound q)).of_isClosed_subset
    (compact_data_closed D q one)
  rintro ⟨z,A,r⟩ ⟨hz,_,ha,hr,_⟩
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  have hb : 1 ≤ Bound q := le_trans (by norm_num : (1:ℝ) ≤ 3) (le_max_left _ _)
  exact ⟨hz.trans hb,ha,(Real.norm_of_nonneg hr.1).le.trans (hr.2.trans hb)⟩

omit [Fintype I] in
theorem StrictPair.feasible {z : Y} {w : Y × (J → ℝ)}
    (h : StrictPair D q z w) : Feasible D q z w := by
  refine ⟨h.1,fun j => ?_⟩
  by_cases he : w.2 j = 0
  · simpa [he] using (h.2 j).1
  have hk := (h.2 j).2 he
  exact ⟨hk.1.le,hk.2.le⟩

private theorem scalar_inside {a b t : ℝ} (ha : |a| < 1) (hb : |a+b| ≤ 1)
    (ht : t ∈ Ico (0:ℝ) 1) : |a+t*b| < 1 := by
  rw [show a+t*b = (1-t)*a+t*(a+b) by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2.le),abs_of_nonneg ht.1]
  linarith [mul_lt_mul_of_pos_left ha (sub_pos.mpr ht.2),mul_le_of_le_one_right ht.1 hb]

omit [Fintype I] in
theorem ClosedTests.bound {z : Y} {A : Y × (J → ℝ) →L[ℝ] Y} {r : ℝ}
    (h : ClosedTests D q z A r) (w) (hw : Feasible D q z w)
    (hw' : ∀ j, |D w.1 j| ≤ 1) (he : ∀ j, |D w.1 j| = 1 → w.2 j = 0) :
    ‖A w‖ ≤ r ∧ ∀ i, |q i w.1| = 1 → |q i (A w)| ≤ r := by
  let u (t : ℝ) := (w.1,t • w.2)
  have hu (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : StrictPair D q z (u t) := by
    refine ⟨hw.1,fun j => ⟨hw' j,fun hj => ?_⟩⟩
    have ha : |D w.1 j| < 1 := (hw' j).lt_of_ne (by
      intro hh
      apply hj
      simp [u,he j hh])
    change |D w.1 j + (1-D z j)*(t*w.2 j)| < 1 ∧ |D w.1 j + (-1-D z j)*(t*w.2 j)| < 1
    rw [mul_left_comm,mul_left_comm (-1-D z j)]
    exact ⟨scalar_inside ha (hw.2 j).1 ht,scalar_inside ha (hw.2 j).2 ht⟩
  let s := {t : ℝ | ‖A (u t)‖ ≤ r ∧ ∀ i, |q i w.1| = 1 → |q i (A (u t))| ≤ r}
  have hs : IsClosed s := by
    unfold s
    simp only [ofPred_and,ofPred_forall]
    refine (isClosed_le (by unfold u; fun_prop) continuous_const).inter ?_
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le (by unfold u; fun_prop) continuous_const
  have hsub : Ico (0:ℝ) 1 ⊆ s := fun t ht => h _ (hu t ht)
  have hm : (1:ℝ) ∈ s := closure_minimal hsub hs
    (by rw [closure_Ico zero_ne_one]; simp)
  simpa [s,u] using hm

private theorem slot_bound {u v d t : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hd : |d| ≤ 1) (ht : |t| ≤ 1) : |u+(t-v)*d| ≤ 3 := by
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith [mul_le_of_le_one_right (abs_nonneg (t-v)) hd,abs_sub t v]

theorem norm_bound {z : Y} {A : Y × (J → ℝ) →L[ℝ] Y} {r : ℝ}
    (hz : ‖z‖ ≤ 1) (h : Admissible D q z A r) (hr : r ≤ 1) : ‖A‖ ≤ Bound q := by
  have hb : 3 ≤ Bound q := le_max_left _ _
  have hp : 0 < Bound q := lt_of_lt_of_le (by norm_num) hb
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hp.le
  intro w hw
  have h₁ : ‖w.1‖ ≤ 1 := (_root_.norm_fst_le w).trans_eq hw
  have h₂ : ‖w.2‖ ≤ 1 := (_root_.norm_snd_le w).trans_eq hw
  have hfe : Feasible D q z ((Bound q)⁻¹ • w) := by
    constructor
    · intro i
      change |q i ((Bound q)⁻¹ • w.1)| ≤ _
      rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
      let G := ContinuousLinearMap.pi q
      change |G w.1 i| ≤ _
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (G w.1) i).trans ((G.le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) h₁).trans (le_max_right _ _)))
    intro j
    have hu : |D w.1 j| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (D w.1) j).trans ((D.norm_map w.1).le.trans h₁)
    have hv : |D z j| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (D z) j).trans ((D.norm_map z).le.trans hz)
    have hd : |w.2 j| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm w.2 j).trans h₂
    have ht (a : ℝ) (ha : |a| ≤ 1) :
        |D ((Bound q)⁻¹ • w.1) j + (a-D z j)*(((Bound q)⁻¹ • w.2) j)| ≤ 1 := by
      rw [map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
        mul_left_comm (a-D z j),← mul_add,abs_mul,abs_of_pos (inv_pos.mpr hp),
        inv_mul_le_iff₀ hp,mul_one]
      exact (slot_bound hu hv hd ha).trans hb
    exact ⟨ht 1 (by norm_num),ht (-1) (by norm_num)⟩
  have ha := (h _ hfe).1.trans hr
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp,mul_one] at ha
  exact ha

theorem witness_of_failure {one : Bool} {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hf : ¬ FiniteBound D q one c) :
    c ∈ (fun p : Data J Y => p.2.2) '' {p | CompactData D q one p} := by
  unfold FiniteBound at hf
  push Not at hf
  obtain ⟨z,hz,hz',A,hA,r,hr,had,i,hi⟩ := hf
  let t := |q i (A (z,1))|
  have ht : 0 < t := lt_of_not_ge (fun h =>
    hi.not_ge ((mul_nonpos_of_nonneg_of_nonpos hc h).trans hr))
  let U := t⁻¹ • A
  have ha : Admissible D q z U c := by
    intro w hw
    have hh : t⁻¹*r ≤ c := (inv_mul_le_iff₀ ht).mpr (by rw [mul_comm]; exact hi.le)
    constructor
    · change ‖t⁻¹ • A w‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
      exact (mul_le_mul_of_nonneg_left (had _ hw).1 (inv_pos.mpr ht).le).trans hh
    intro j hj
    change |q j (t⁻¹ • A w)| ≤ _
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ht)]
    exact (mul_le_mul_of_nonneg_left ((had _ hw).2 j hj) (inv_pos.mpr ht).le).trans hh
  refine ⟨(z,U,c),⟨hz.le,hz',norm_bound D q hz.le ha hc',⟨hc,hc'⟩,?_,⟨i,?_⟩,?_⟩,rfl⟩
  · intro e
    obtain ⟨y,hy⟩ := hA e
    refine ⟨y,fun w => ?_⟩
    obtain ⟨a,ha'⟩ := hy w
    exact ⟨t⁻¹*a,by rw [mul_smul,ha']; rfl⟩
  · change |q i (t⁻¹ • A (z,1))| = 1
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ht)]
    exact inv_mul_cancel₀ ht.ne'
  exact fun w hw => ha w (StrictPair.feasible D q hw)

theorem compact_witness {one : Bool} {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (hf : ∀ r ∈ Ioo c 1, ¬ FiniteBound D q one r) :
    ∃ (z : Y) (A : Y × (J → ℝ) →L[ℝ] Y), CompactData D q one (z,A,c) := by
  have hs := ((compact_data D q one).image
    (show Continuous (fun p : Data J Y => p.2.2) by fun_prop)).isClosed
  have hm : c ∈ closure (Ioo c 1) := by rw [closure_Ioo hc'.ne]; simp [hc'.le]
  obtain ⟨⟨z,A,t⟩,hp,rfl⟩ := closure_minimal
    (fun r hr => witness_of_failure D q (hc.trans hr.1.le) hr.2.le (hf r hr)) hs hm
  exact ⟨z,A,hp⟩

#print axioms compact_data
#print axioms ClosedTests.bound
#print axioms norm_bound
#print axioms compact_witness
end Winter.Numerical.MeanGraph
