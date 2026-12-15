import NumericalMean
import NumericalActive
import NumericalImproved

/-!
The Banach space of continuous functions on J disjoint copies of a
compact probability space, subject to a constraint on their means and
I further scalar observations. The variable y records the means. Since
the encoding D is isometric, recording y does not affect the norm.
-/
noncomputable section
open Set MeasureTheory
namespace Winter.Numerical
variable {M I J Y : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    [Fintype J] [Fintype I] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Y →ₗᵢ[ℝ] (J → ℝ)) (q : I → StrongDual ℝ Y)

def meanConstraints :
    Y × (J → C(M,ℝ)) × (I → ℝ) →L[ℝ] (J → ℝ) × (I → ℝ) :=
  let π₁ := ContinuousLinearMap.fst ℝ Y ((J → C(M,ℝ)) × (I → ℝ))
  let π₂ := ContinuousLinearMap.snd ℝ Y ((J → C(M,ℝ)) × (I → ℝ))
  let r := (ContinuousLinearMap.fst ℝ (J → C(M,ℝ)) (I → ℝ)).comp π₂
  let s := (ContinuousLinearMap.snd ℝ (J → C(M,ℝ)) (I → ℝ)).comp π₂
  let m := ContinuousLinearMap.pi (fun j : J =>
    (mean μ).comp ((ContinuousLinearMap.proj j).comp r))
  (D.toContinuousLinearMap.comp π₁ - m).prod (s - (ContinuousLinearMap.pi q).comp π₁)

abbrev MeanGraph := ↥(LinearMap.ker (meanConstraints μ D q).toLinearMap)

set_option backward.isDefEq.respectTransparency false
namespace MeanGraph
instance [CompleteSpace Y] : CompleteSpace (MeanGraph μ D q) :=
  (meanConstraints μ D q).isClosed_ker.isComplete.completeSpace_coe

def L : MeanGraph μ D q →L[ℝ] Y :=
  (ContinuousLinearMap.fst _ _ _).comp (LinearMap.ker (meanConstraints μ D q).toLinearMap).subtypeL

def R : MeanGraph μ D q →L[ℝ] (J → C(M,ℝ)) :=
  (ContinuousLinearMap.fst _ _ _).comp ((ContinuousLinearMap.snd _ _ _).comp
    (LinearMap.ker (meanConstraints μ D q).toLinearMap).subtypeL)

def Q (i : I) : StrongDual ℝ (MeanGraph μ D q) := (q i).comp (L μ D q)

omit [Fintype I] in
theorem Q_apply (i : I) (x : MeanGraph μ D q) : Q μ D q i x = q i (L μ D q x) := rfl

omit [Fintype I] in
theorem coordinates (x : MeanGraph μ D q) :
    D (L μ D q x) = (fun j => mean μ (R μ D q x j)) ∧
    x.val.2.2 = (fun i => Q μ D q i x) := by
  have h : (D (L μ D q x) - (fun j => mean μ (R μ D q x j)),
    x.val.2.2 - (fun i => Q μ D q i x)) = (0,0) := x.property
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst h),sub_eq_zero.mp (congrArg Prod.snd h)⟩

omit [Fintype I] in
theorem norm_L_le (x : MeanGraph μ D q) : ‖L μ D q x‖ ≤ ‖R μ D q x‖ := by
  rw [← D.norm_map,(coordinates μ D q x).1,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  rw [Real.norm_eq_abs]
  exact (mean_le μ _).trans (norm_le_pi_norm _ j)

theorem norm_eq (x : MeanGraph μ D q) :
    ‖x‖ = max ‖R μ D q x‖ ‖fun i => Q μ D q i x‖ := by
  rw [← (coordinates μ D q x).2]
  change ‖x.val‖ = _
  rw [Prod.norm_def,Prod.norm_def]
  exact max_eq_right ((norm_L_le μ D q x).trans (le_max_left _ _))

theorem norming : Norming (R μ D q) (Q μ D q) := by
  intro x b
  rw [norm_eq,max_le_iff]
  exact and_congr_right fun h => by
    rw [pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)]
    simp only [Real.norm_eq_abs]

def pack (y : Y) (F : J → C(M,ℝ)) (h : ∀ j, mean μ (F j) = D y j) :
    MeanGraph μ D q :=
  ⟨(y,F,fun i => q i y),show (D y - (fun j => mean μ (F j)),
    (fun i => q i y) - (fun i => q i y)) = (0,0) from
      Prod.ext (sub_eq_zero.mpr (funext h).symm) (sub_self _)⟩

private def constant : ℝ →L[ℝ] C(M,ℝ) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const _
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (by
      intro y
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _ => le_rfl))

def C : Y →L[ℝ] MeanGraph μ D q :=
  let G := ContinuousLinearMap.pi (fun j : J =>
    constant (M := M) |>.comp ((ContinuousLinearMap.proj j).comp D.toContinuousLinearMap))
  ((ContinuousLinearMap.id ℝ Y).prod (G.prod (ContinuousLinearMap.pi q))).codRestrict _ (by
    intro y
    exact (pack μ D q y (fun j => ContinuousMap.const M (D y j))
      (fun j => mean_const μ _)).property)

omit [Fintype I] in
@[simp] theorem LC (y : Y) : L μ D q (C μ D q y) = y := rfl

omit [Fintype I] in
theorem RC (y : Y) (j : J) : R μ D q (C μ D q y) j = ContinuousMap.const M (D y j) := rfl

omit [Fintype I] in
@[simp] theorem R_C (y : Y) : ‖R μ D q (C μ D q y)‖ = ‖y‖ := by
  apply le_antisymm _ (norm_L_le μ D q (C μ D q y))
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  rw [RC,ContinuousMap.norm_le _ (norm_nonneg _)]
  exact fun _ => (norm_le_pi_norm _ j).trans_eq (D.norm_map y)

instance [Nontrivial Y] : Nontrivial (MeanGraph μ D q) := by
  have h : Function.Surjective (L μ D q) := fun y => ⟨C μ D q y,rfl⟩
  exact h.nontrivial

theorem mean_closed : MeanClosed μ (R μ D q) (Q μ D q) := by
  classical
  intro j b hb
  let F (k : J) := if k = j then b else (0:C(M,ℝ))
  have hF (k : J) : mean μ (F k) = D 0 k := by
    unfold F
    split <;> simp [hb]
  refine ⟨pack μ D q 0 F hF,show F j = b by simp [F],?_,?_⟩
  · intro k hk
    exact show F k = 0 by simp [F,hk]
  intro i
  exact map_zero (q i)

theorem base [T2Space M] [μ.OuterRegular] [NullSingletonClass μ]
    (T : MeanGraph μ D q →L[ℝ] MeanGraph μ D q) : ‖(R μ D q).comp T‖ ≤ radius T :=
  mean_base μ (norming μ D q) (mean_closed μ D q) T



def StrictCube (q : I → StrongDual ℝ Y) : Prop :=
  ∀ w : I → ℝ, (∀ i, |w i| ≤ 1) → ∃ y : Y, ‖y‖ < 1 ∧ ∀ i, q i y = w i

theorem cube (hc : StrictCube q) : CubeApprox (Q μ D q) := by
  intro w hw ε hε
  obtain ⟨y,hy,h⟩ := hc w hw
  refine ⟨C μ D q y, (norming μ D q _ _).mpr ⟨by rw [R_C]; exact hy.le,?_⟩,?_⟩
  · intro i
    rw [Q_apply,LC,h]
    exact hw i
  intro i
  rw [Q_apply,LC,h,sub_self,abs_zero]
  exact hε.le

theorem lower [T2Space M] [μ.OuterRegular] [NullSingletonClass μ] [Nontrivial Y]
    (hc : StrictCube q) : 9/20 ≤ index (MeanGraph μ D q) :=
  simultaneous_index_improved (norming μ D q) (cube μ D q hc) (base μ D q)

def Unital : Prop :=
  ∃ u : MeanGraph μ D q, ‖u‖ ≤ 1 ∧ (∀ j p, R μ D q u j p = 1) ∧ ∀ i, Q μ D q i u = 1

theorem unital (e : Y) (he : ‖e‖ ≤ 1) (hD : ∀ j, D e j = 1) (hq : ∀ i, q i e = 1) :
    Unital μ D q := by
  refine ⟨C μ D q e,(norming μ D q _ _).mpr ⟨by rwa [R_C],?_⟩,?_,hq⟩
  · intro i
    rw [Q_apply,LC,hq,abs_one]
  exact fun j _ => hD j

def StrictData : Prop :=
  ∀ (w : I → ℝ), (∀ i, |w i| ≤ 1) → ∀ s : J → Set M, (∀ j, (s j).Finite) →
    ∀ f : (j : J) → s j → ℝ, (∀ j x, |f j x| ≤ 1) →
    ∃ u : MeanGraph μ D q, ‖u‖ ≤ 1 ∧ (∀ i, Q μ D q i u = w i) ∧
      (∀ j (x : s j), R μ D q u j x = f j x) ∧ (∀ j x, x ∉ s j → |R μ D q u j x| < 1)

theorem strict [T2Space M] [FirstCountableTopology M] [μ.WeaklyRegular]
    [NullSingletonClass μ] (hc : StrictCube q) : StrictData μ D q := by
  intro w hw s hs f hf
  obtain ⟨y,hy,he⟩ := hc w hw
  have hm (j : J) : |D y j| < 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ j).trans_lt ((D.norm_map y).trans_lt hy)
  choose u hu hu' hlt hmean using fun j => fixed_mean μ (hs j) (f j) (hf j) (hm j)
  refine ⟨pack μ D q y u hmean,(norming μ D q _ _).mpr ⟨?_,?_⟩,he,hu',hlt⟩
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hu
  intro i
  change |q i y| ≤ 1
  rw [he]
  exact hw i

def transfer (s : Y →L[ℝ] Y) : MeanGraph μ D q →L[ℝ] MeanGraph μ D q :=
  (C μ D q).comp (s.comp (L μ D q))

theorem upper (s : Y →L[ℝ] Y) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hb : ∀ y : Y, ‖y‖ ≤ 1 → ‖s y‖ ≤ r)
    (hv : ∀ y : Y, ‖y‖ ≤ 1 → ∀ i, |q i (s y)| ≤ 1)
    (ha : ∀ i y, ‖y‖ ≤ 1 → (∀ j, |q j y| ≤ 1) → |q i y| = 1 → |q i (s y)| ≤ r)
    (hw : ∃ y : Y, ‖y‖ ≤ 1 ∧ (∀ i, |q i y| ≤ 1) ∧ ∃ j, |q j (s y)| = 1) :
    index (MeanGraph μ D q) ≤ r := by
  let T := transfer μ D q s
  have hT : ‖T‖ = 1 := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
      intro x hx
      have hy := (norm_L_le μ D q x).trans (((norming μ D q _ _).mp hx.le).1)
      apply (norming μ D q _ _).mpr
      change ‖R μ D q (C μ D q (s (L μ D q x)))‖ ≤ 1 ∧ _
      rw [R_C]
      exact ⟨(hb _ hy).trans hr',hv _ hy⟩
    obtain ⟨y,hy,hq,j,hj⟩ := hw
    have hcy : ‖C μ D q y‖ ≤ 1 := (norming μ D q _ _).mpr ⟨by rwa [R_C],hq⟩
    have hh := ((norming μ D q _ _).mp (T.le_opNorm (C μ D q y))).2 j
    change |q j (s y)| ≤ _ at hh
    exact hj.symm.trans_le (hh.trans (mul_le_of_le_one_right (norm_nonneg _) hcy))
  apply (index_le _ hT).trans
  apply radius_le_active (norming μ D q) hr
  · intro x hx
    change ‖R μ D q (C μ D q (s (L μ D q x)))‖ ≤ r
    rw [R_C]
    exact hb _ ((norm_L_le μ D q x).trans (((norming μ D q _ _).mp hx).1))
  intro i x hx he
  obtain ⟨hr'',hq⟩ := (norming μ D q _ _).mp hx
  exact ha i (L μ D q x) ((norm_L_le μ D q x).trans hr'') hq he

#print axioms norming
#print axioms mean_closed
#print axioms base
#print axioms lower
#print axioms unital
#print axioms strict
#print axioms upper
end MeanGraph
end Winter.Numerical
