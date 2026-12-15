import NumericalFaceThreshold
import NumericalMeanGraph

/-! Simultaneous linear interpolation on a positive-measure closed set,
with exact threshold given by one signed combination of the means. -/
noncomputable section
open Set MeasureTheory
namespace Winter.Numerical.MeanGraph
variable {M I J Y X : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    [Fintype J] [Fintype I] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Y →ₗᵢ[ℝ] (J → ℝ)) (q : I → StrongDual ℝ Y)
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set M} {κ K : ℝ}

set_option backward.isDefEq.respectTransparency false

theorem linear_lift [μ.WeaklyRegular] (hs : IsClosed s) (hg : IsGδ s)
    (F : J → X →L[ℝ] C(M,ℝ)) (hF : ∀ j, ‖F j‖ ≤ 1)
    (V : X →L[ℝ] (I → ℝ)) (hV : ‖V‖ ≤ 1)
    (B : (I → ℝ) →L[ℝ] Y) (hB : ‖B‖ ≤ κ) (hsec : ∀ v i, q i (B v) = v i)
    (hk : 1 ≤ K) (hp : κ + μ.real s < (1 - μ.real s)*K) :
    ∃ T : X →L[ℝ] MeanGraph μ D q, ‖T‖ ≤ K ∧ ∀ x,
      (∀ i, Q μ D q i (T x) = V x i) ∧
      (∀ j, EqOn (R μ D q (T x) j) (F j x) s) ∧
      (‖x‖ ≤ 1 → ∀ j p, p ∉ s → |R μ D q (T x) j p| < K) := by
  let b := B.comp V
  let z := D.toContinuousLinearMap.comp b
  let g (j : J) := (ContinuousLinearMap.proj j).comp z
  have hg' (j : J) : ‖g j‖ ≤ κ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm ((norm_nonneg _).trans hB)
    intro x hx
    apply (norm_le_pi_norm (D (B (V x))) j).trans
    rw [D.norm_map]
    have hv' : ‖V x‖ ≤ 1 := (V.le_opNorm x).trans (by rwa [hx,mul_one])
    exact (B.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv').trans hB)
  choose P hP he using fun j => linear_fixed_mean μ hs hg (F j) (g j) (hF j) (hg' j) hk hp
  let T : X →L[ℝ] MeanGraph μ D q :=
    (b.prod ((ContinuousLinearMap.pi P).prod V)).codRestrict _ (by
      intro x
      change (D (b x) - (fun j => mean μ (P j x)), V x - (fun i => q i (b x))) = (0,0)
      exact Prod.ext (sub_eq_zero.mpr (funext fun j => (he j x).2.1.symm))
        (sub_eq_zero.mpr (funext fun i => (hsec (V x) i).symm)))
  refine ⟨T,?_,fun x => ⟨hsec (V x),fun j => (he j x).1,fun hx j => (he j x).2.2 hx⟩⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (zero_le_one.trans hk)
  intro x hx
  apply (norming μ D q _ _).mpr
  constructor
  · rw [pi_norm_le_iff_of_nonneg (zero_le_one.trans hk)]
    intro j
    exact ((P j).le_opNorm x).trans (by rw [hx,mul_one]; exact hP j)
  intro i
  change |q i (B (V x))| ≤ K
  rw [hsec,← Real.norm_eq_abs]
  exact (norm_le_pi_norm (V x) i).trans ((V.le_opNorm x).trans (by rw [hx,mul_one]; exact hV.trans hk))

omit [T2Space M] in
/-- The lower certificate only uses one datum. It rules out attaining
the infimum even for extensions chosen separately for each function. -/
theorem obstruction [μ.IsOpenPosMeasure]
    (hs : IsClosed s) (hc : (s ∩ closure sᶜ).Nonempty)
    (v : I → ℝ) (h : J → ℝ) (h₁ : ∑ j, |h j| = 1)
    (he : ∀ y, (∀ i, q i y = v i) → ∑ j, h j * D y j = κ)
    (u : MeanGraph μ D q) (hu : ‖u‖ ≤ K)
    (hv : ∀ i, Q μ D q i u = v i)
    (ha : ∀ j p, p ∈ s → h j * R μ D q u j p = -|h j|) :
    κ + μ.real s < (1 - μ.real s)*K := by
  let f := ∑ j, h j • R μ D q u j
  have hm : mean μ f = κ := by
    unfold f
    rw [map_sum,← he (L μ D q u) hv,(coordinates μ D q u).1]
    exact Finset.sum_congr rfl (fun j _ => by rw [map_smul,smul_eq_mul])
  have hf : ‖f‖ ≤ K := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j, |h j| * K := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ j).trans
          (((norming μ D q _ _).mp hu).1)) (abs_nonneg _)
      _ = K := by rw [← Finset.sum_mul,h₁,one_mul]
  have hneg (p) (hp : p ∈ s) : f p = -1 := by
    unfold f
    rw [ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply,smul_eq_mul,ha _ p hp,Finset.sum_neg_distrib,h₁]
  have ht := mean_strict μ hs hc hf hneg
  rw [hm] at ht
  linarith

theorem linear_lift_iff [μ.WeaklyRegular] [μ.IsOpenPosMeasure]
    (hs : IsClosed s) (hg : IsGδ s) (hc : (s ∩ closure sᶜ).Nonempty)
    (F : J → X →L[ℝ] C(M,ℝ)) (hF : ∀ j, ‖F j‖ ≤ 1)
    (V : X →L[ℝ] (I → ℝ)) (hV : ‖V‖ ≤ 1)
    (B : (I → ℝ) →L[ℝ] Y) (hB : ‖B‖ ≤ κ) (hsec : ∀ v i, q i (B v) = v i)
    (hk : 1 ≤ K)
    (x : X) (hx : ‖x‖ ≤ 1) (h : J → ℝ) (h₁ : ∑ j, |h j| = 1)
    (he : ∀ y, (∀ i, q i y = V x i) → ∑ j, h j * D y j = κ)
    (ha : ∀ j p, p ∈ s → h j * F j x p = -|h j|) :
    (∃ T : X →L[ℝ] MeanGraph μ D q, ‖T‖ ≤ K ∧ ∀ x,
      (∀ i, Q μ D q i (T x) = V x i) ∧
      (∀ j, EqOn (R μ D q (T x) j) (F j x) s))
    ↔ κ + μ.real s < (1 - μ.real s)*K := by
  constructor
  · rintro ⟨T,hT,hd⟩
    apply obstruction μ D q hs hc (V x) h h₁ he (T x)
      ((T.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hT)) (hd x).1
    intro j p hp
    rw [(hd x).2 j hp]
    exact ha j p hp
  intro hp
  obtain ⟨T,hT,hd⟩ := linear_lift μ D q hs hg F hF V hV B hB hsec hk hp
  exact ⟨T,hT,fun x => ⟨(hd x).1,(hd x).2.1⟩⟩

/-- Boundary data on the same closed set in every copy of M and all
isolated points. On the unit interval use t ↦ min(t,p) for the retraction. -/
theorem boundary_lift_iff [μ.WeaklyRegular] [μ.IsOpenPosMeasure] [CompactSpace s]
    (hs : IsClosed s) (hg : IsGδ s) (hc : (s ∩ closure sᶜ).Nonempty)
    (e : C(M,s)) (he : ∀ z : s, e z = z)
    (B : (I → ℝ) →L[ℝ] Y) (hB : ‖B‖ ≤ κ) (hsec : ∀ v i, q i (B v) = v i)
    (hk : 1 ≤ K)
    (v : I → ℝ) (hv : ‖v‖ ≤ 1) (h : J → ℝ) (h₁ : ∑ j, |h j| = 1)
    (hdual : ∀ y, (∀ i, q i y = v i) → ∑ j, h j * D y j = κ) :
    (∃ T : ((J → C(s,ℝ)) × (I → ℝ)) →L[ℝ] MeanGraph μ D q, ‖T‖ ≤ K ∧
      ∀ x, (∀ i, Q μ D q i (T x) = x.2 i) ∧
        (∀ j, ∀ p : s, R μ D q (T x) j p = x.1 j p))
    ↔ κ + μ.real s < (1 - μ.real s)*K := by
  let V := ContinuousLinearMap.snd ℝ (J → C(s,ℝ)) (I → ℝ)
  let F (j : J) := (ContinuousMap.compCLM ℝ ℝ e).comp
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (J → C(s,ℝ)) (I → ℝ)))
  have hF (j : J) : ‖F j‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro x hx
    rw [Prod.norm_def] at hx
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro z
    exact ((x.1 j).norm_coe_le_norm (e z)).trans
      ((norm_le_pi_norm _ j).trans (le_trans (le_max_left _ _) hx.le))
  have hV : ‖V‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro x hx
    rw [Prod.norm_def] at hx
    exact le_trans (le_max_right _ _) hx.le
  let w (j : J) := if h j < 0 then (1:ℝ) else -1
  let x := ((fun j => ContinuousMap.const s (w j)),v)
  have hx : ‖x‖ ≤ 1 := by
    rw [Prod.norm_def,max_le_iff]
    refine ⟨?_,hv⟩
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro z
    change ‖w j‖ ≤ 1
    unfold w
    split <;> norm_num
  have ha (j) (p) (_ : p ∈ s) : h j * F j x p = -|h j| := by
    change h j * w j = _
    unfold w
    split
    · next hj => rw [abs_of_neg hj]; ring
    · next hj => rw [abs_of_nonneg (le_of_not_gt hj)]; ring
  rw [← linear_lift_iff μ D q hs hg hc F hF V hV B hB hsec hk x hx h h₁ hdual ha]
  have hval (j) (y) (p : s) : F j y p = y.1 j p := by
    change y.1 j (e p) = y.1 j p
    rw [he p]
  constructor
  · rintro ⟨T,hT,hh⟩
    refine ⟨T,hT,fun y => ⟨(hh y).1,?_⟩⟩
    intro j p hp
    exact ((hh y).2 j ⟨p,hp⟩).trans (hval j y ⟨p,hp⟩).symm
  rintro ⟨T,hT,hh⟩
  exact ⟨T,hT,fun y => ⟨(hh y).1,fun j p => ((hh y).2 j p.property).trans (hval j y p)⟩⟩

#print axioms linear_lift
#print axioms obstruction
#print axioms linear_lift_iff
#print axioms boundary_lift_iff
end Winter.Numerical.MeanGraph
