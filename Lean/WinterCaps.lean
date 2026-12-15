import WinterContent
import WinterBinary

/-! Quantitative loss in a single restriction.  The geometric estimate is
valid for any convex body, with any additive Haar normalization. -/
noncomputable section
open Set Module MeasureTheory
open scoped ENNReal Pointwise Classical
namespace Winter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {K R : Set E}

/-- The cap beyond the indicated level contains the contraction, about
the vertex p, of the portion of the body in the positive half-space. -/
theorem one_cap (hk : IsCompact K) (hc : Convex ℝ K) (f : E →ₗ[ℝ] ℝ)
    {p : E} (hp : p ∈ K) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    r ^ finrank ℝ E * μ.real {x ∈ K | 0 < f x} ≤
      μ.real {x ∈ K | (1 - r) * f p < f x} := by
  let T := {x ∈ K | 0 < f x}
  have hs : (fun y => (1-r) • p + y) '' (r • T) ⊆ {x ∈ K | (1-r) * f p < f x} := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp hy
    refine ⟨hc hp hx.1 (sub_nonneg.mpr hr') hr.le (by ring),?_⟩
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact lt_add_of_pos_right _ (mul_pos hr hx.2)
  have hv := measureReal_mono (μ := μ) hs (measure_ne_top_of_subset
    (show {x ∈ K | (1-r) * f p < f x} ⊆ K from fun _ h => h.1) hk.measure_lt_top.ne)
  rw [measureReal_def, image_add_left, measure_preimage_add, μ.addHaar_smul_of_nonneg hr.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← measureReal_def] at hv
  exact hv

/-- A slab misses two disjoint caps.  Symmetry of the body is unnecessary. -/
theorem two_caps (hk : IsCompact K) (hc : Convex ℝ K) (hR : R ⊆ K)
    (f : E →ₗ[ℝ] ℝ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hr' : r ≤ 1)
    {p n : E} (hp : p ∈ K) (hn : n ∈ K) (hfp : f p = a) (hfn : f n = -a)
    (hb : ∀ x ∈ R, |f x| ≤ (1-r) * a) :
    μ.real R + r ^ finrank ℝ E * μ.real K ≤ μ.real K := by
  have hne : f ≠ 0 := by
    intro he
    rw [he,LinearMap.zero_apply] at hfp
    exact ha.ne hfp
  have hzero : ∀ᵐ x ∂μ, f x ≠ 0 := by
    rw [ae_iff]
    apply measure_mono_null _ (μ.addHaar_submodule (LinearMap.ker f)
      (fun h => hne (LinearMap.ker_eq_top.mp h)))
    exact fun _ h => LinearMap.mem_ker.mpr (not_not.mp h)
  let Tp := {x ∈ K | 0 < f x}
  let Tn := {x ∈ K | 0 < (-f) x}
  have heq : μ.real K = μ.real (Tp ∪ Tn) := by
    apply measureReal_congr
    filter_upwards [hzero] with x hx
    apply propext
    constructor
    · intro h
      rcases lt_or_gt_of_ne hx with h'|h'
      · exact Or.inr ⟨h,neg_pos.mpr h'⟩
      · exact Or.inl ⟨h,h'⟩
    · rintro (h|h) <;> exact h.1
  let b := (1-r) * a
  let Cp := {x ∈ K | b < f x}
  let Cn := {x ∈ K | b < (-f) x}
  have hm : MeasurableSet Cn := hk.measurableSet.inter
    (isOpen_lt continuous_const (-f).continuous_of_finiteDimensional).measurableSet
  have hm' : MeasurableSet Cp := hk.measurableSet.inter
    (isOpen_lt continuous_const f.continuous_of_finiteDimensional).measurableSet
  have hd : Disjoint R Cp :=
    disjoint_left.mpr fun x h hx => (abs_le.mp (hb x h)).2.not_gt hx.2
  have hd' : Disjoint (R ∪ Cp) Cn := by
    apply disjoint_left.mpr
    intro x hx h
    have hh : b < -f x := h.2
    rcases hx with hx | hx
    · have hh' : -b ≤ f x := (abs_le.mp (hb x hx)).1
      linarith
    · have hh' : b < f x := hx.2
      have hb' : 0 ≤ b := mul_nonneg (sub_nonneg.mpr hr') ha.le
      linarith
  have hs : Cp ⊆ K := fun _ h => h.1
  have hs' : Cn ⊆ K := fun _ h => h.1
  have hfin {T : Set E} (ht : T ⊆ K) := measure_ne_top_of_subset ht (hk.measure_lt_top (μ := μ)).ne
  have hv := measureReal_mono (μ := μ) (union_subset (union_subset hR hs) hs') hk.measure_lt_top.ne
  rw [measureReal_union hd' hm (hfin (union_subset hR hs)) (hfin hs'),
      measureReal_union hd hm' (hfin hR) (hfin hs)] at hv
  have hvp : r ^ finrank ℝ E * μ.real Tp ≤ μ.real Cp := by
    simpa only [hfp] using one_cap μ hk hc f hp hr hr'
  have hvn : r ^ finrank ℝ E * μ.real Tn ≤ μ.real Cn := by
    have hfn' : (-f) n = a := by rw [LinearMap.neg_apply,hfn,neg_neg]
    simpa only [hfn'] using one_cap μ hk hc (-f) hn hr hr'
  have hs0 : μ.real K ≤ μ.real Tp + μ.real Tn := heq.le.trans (measureReal_union_le _ _)
  linarith [mul_le_mul_of_nonneg_left hs0 (pow_nonneg hr.le (finrank ℝ E))]

#print axioms two_caps
end Winter

namespace Winter.Cloud
open AffineExtension Shadow
variable {L : Type*} {A : Cloud L} {Q F : Finset L} {x y : L} {u : Func L}

theorem restricted_body_subset (h : F ⊆ Q) :
    A.restrictFace h '' body Q (A.valAt Q) ⊆ body F (A.valAt F) := by
  rintro _ ⟨v,hv,rfl⟩ i hi
  rw [at_restrict h hi]
  exact hv i (h hi)

theorem convex_body (A : Cloud L) (F : Finset L) :
    Convex ℝ (body F (A.valAt F)) := by
  intro u hu v hv a b ha hb hab i hi
  rw [map_add,map_smul,map_smul]
  exact convex_Icc (0:ℝ) 1 (hu i hi) (hv i hi) ha hb hab

/-- An affine test with a fixed difference outside F produces a slab in
the effect space of F. A difference 2a excludes a relative fraction
(1 - 1/a)^rank of that space. -/
theorem restriction_loss (h : F ⊆ Q) (hx : x ∈ Q) (hy : y ∈ Q)
    (hu : u ∈ A.V) (hsmall : ∀ z ∈ F, |u z| ≤ 1)
    {a : ℝ} (ha : 1 < a) (hgap : ∀ v ∈ A.V, (∀ z ∈ F, v z = u z) → v x - v y = 2*a)
    (ν : Measure (A.Space F)) [ν.IsAddHaarMeasure] :
    ν.real (A.restrictFace h '' body Q (A.valAt Q)) +
      (1 - 1/a) ^ A.rankV F * ν.real (body F (A.valAt F)) ≤ ν.real (body F (A.valAt F)) := by
  let f := (A.probe F x - A.probe F y).toLinearMap
  have hd := hgap u hu (fun _ _ => rfl)
  have hv (v : Func L) (hv : v ∈ A.V) (w : A.Space F)
      (hw : ∀ i ∈ F, A.valAt F i w = v i) : f w = v x - v y := by
    let w' := A.prolong F w
    have hg := hgap (u + (w'.val - v)) (A.V.add_mem hu (A.V.sub_mem w'.property hv)) (by
      intro z hz
      change u z + ((A.prolong F w).val z - v z) = u z
      rw [prolong_val _ _ _ _ hz,hw z hz,sub_self,add_zero])
    change (u x + (w'.val x - v x)) - (u y + (w'.val y - v y)) = 2*a at hg
    change w'.val x - w'.val y = v x - v y
    linarith
  have hf0 : f (A.unitVec F) = 0 := by
    rw [hv 1 A.unit _ (fun _ hi => A.at_unit hi)]
    exact sub_self (1:ℝ)
  have hf1 : f (A.rep F u hu) = 2*a :=
    (hv u hu _ (fun _ hi => at_rep hi hu)).trans hd
  let p := (1/2:ℝ) • (A.unitVec F + A.rep F u hu)
  let n := (1/2:ℝ) • (A.unitVec F - A.rep F u hu)
  have hp : p ∈ body F (A.valAt F) := by
    intro z hz
    unfold p
    rw [map_smul,map_add,at_unit _ hz,at_rep hz,smul_eq_mul]
    constructor <;> linarith [abs_le.mp (hsmall z hz)]
  have hn : n ∈ body F (A.valAt F) := by
    intro z hz
    unfold n
    rw [map_smul,map_sub,at_unit _ hz,at_rep hz,smul_eq_mul]
    constructor <;> linarith [abs_le.mp (hsmall z hz)]
  have ha' : 0 < a := zero_lt_one.trans ha
  have hr : 0 < 1 - 1/a := sub_pos.mpr ((div_lt_one ha').mpr ha)
  refine two_caps ν (A.compact_body F) (A.convex_body F) (restricted_body_subset h) f ha'
    hr (sub_le_self _ (by positivity)) hp hn ?_ ?_ ?_
  · unfold p
    rw [map_smul,map_add,hf0,hf1,smul_eq_mul]
    ring
  · unfold n
    rw [map_smul,map_sub,hf0,hf1,smul_eq_mul]
    ring
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨v,hv',rfl⟩ := has_rep w
  rw [sub_sub_cancel,div_mul_cancel₀ _ ha'.ne',hv v hv' _ (by
    intro i hi
    rw [at_restrict h hi,at_rep (h hi)]),abs_le]
  have he := (body_rep hv' (Finset.Subset.refl Q)).mp hw
  constructor <;> linarith [(he x hx).1,(he x hx).2,(he y hy).1,(he y hy).2]

#print axioms restriction_loss

variable {W : Finset L → ℝ}

theorem Calibration.cylinder_sum (C : A.Calibration W Q) (hr : A.Reached Q) (hne : Q.Nonempty) :
    ∑ G ∈ A.facets Q, C.c G * C.μ.real
      (cylinder (A.axis Q G) (C.r G) (body Q (A.valAt Q))) = W Q := by
  let _ := C.haar
  have hp (G) (hg : G ∈ A.facets Q) (i) (hi : i ∈ Q) :
      0 ≤ A.valAt Q i (A.axis Q G) := by
    have h := mem_facets.mp hg
    rw [at_axis h hi]
    by_cases he : i ∈ G
    · exact ((A.sl h).2.1 _ he).ge
    exact ((A.sl h).2.2 _ hi he).le
  have hbal (i) (hi : i ∈ Q) :
      ∑ G ∈ A.facets Q, C.c G * A.valAt Q i (A.axis Q G) = C.b := by
    rw [← C.balance i hi]
    exact Finset.sum_congr rfl fun G hg => by rw [at_axis (mem_facets.mp hg) hi]
  rw [C.parent]
  exact Shadow.balance C.μ Q (A.valAt Q) (A.facets Q) (A.axis Q) C.r C.c C.b
    (fun _ hi => A.at_unit hi) (separates hr) (compact_body A Q) hne hp
    (fun _ hg => axis_positive (mem_facets.mp hg)) C.coord C.coord₀ hbal

/-- A bound on one exceptional restriction already gives a deficit
against the flag count, regardless of any deficit in the children. -/
theorem Calibrated.slab_loss (H : A.Calibrated W) (hr : A.Reached Q) (h : A.MaxFace F Q)
    {r : ℝ} (hr' : r ≤ 1)
    (hR : (A.haar F).real (A.restrictFace h.1.1 '' body Q (A.valAt Q)) +
      r * (A.haar F).real (body F (A.valAt F)) ≤ (A.haar F).real (body F (A.valAt F))) :
    r * A.flags F ≤ (A.flags Q : ℝ) - W Q := by
  have hs := lt_of_le_of_lt (Finset.card_pos.mpr h.1.2.1 : 1 ≤ _)
    (Finset.card_lt_card h.2.1)
  obtain ⟨C⟩ := H.step Q hr hs
  let _ := C.haar
  let b (G) := C.c G * C.μ.real (cylinder (A.axis Q G) (C.r G) (body Q (A.valAt Q)))
  have hpos (G) (hg : G ∈ A.facets Q) : 0 ≤ (A.flags G : ℝ) - b G := by
    have hm := mem_facets.mp hg
    refine sub_nonneg.mpr (le_trans ?_ (H.bound (.step hr hm)))
    unfold b
    rw [C.child G hg,window_value hm (C.coord G hg) _ (A.haar G),
        cylinder_restriction hm (C.coord G hg) _ (A.haar G)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (measureReal_mono (restricted_body_subset hm.1.1) (A.compact_body G).measure_lt_top.ne)
      (factor_pos hm (C.coord G hg) _ _).le) (C.pos G hg).le
  have hf := mem_facets.mpr h
  have hv := Finset.single_le_sum hpos hf
  have hb : ∑ G ∈ A.facets Q, b G = W Q :=
    C.cylinder_sum hr (Finset.card_pos.mp (lt_trans Nat.zero_lt_one hs))
  rw [Finset.sum_sub_distrib,hb,← A.flag_rec hs] at hv
  have ht : b F + r * W F ≤ W F := by
    unfold b
    rw [C.child F hf, window_value h (C.coord F hf) _ (A.haar F),
        cylinder_restriction h (C.coord F hf) _ (A.haar F)]
    have hm := mul_le_mul_of_nonneg_left hR (factor_pos h (C.coord F hf) C.μ (A.haar F)).le
    linarith only [mul_le_mul_of_nonneg_left hm (C.pos F hf).le]
  have hx := mul_le_mul_of_nonneg_left
    (H.bound (.step hr h)) (sub_nonneg.mpr hr')
  exact le_trans (by linarith only [ht,hx]) hv

theorem Calibrated.witness_loss (H : A.Calibrated W) (hr : A.Reached Q) (h : A.MaxFace F Q)
    (hx : x ∈ Q) (hy : y ∈ Q) (hu : u ∈ A.V) (hsmall : ∀ z ∈ F, |u z| ≤ 1)
    (hgap : ∀ v ∈ A.V, (∀ z ∈ F, v z = u z) → v x - v y = 4) :
    (1/2 : ℝ) ^ A.rankV F * A.flags F ≤ (A.flags Q : ℝ) - W Q := by
  apply H.slab_loss hr h (pow_le_one₀ (by norm_num) (by norm_num))
  have hm := restriction_loss h.1.1 hx hy hu hsmall (a := 2) (by norm_num)
    (by norm_num; exact hgap) (A.haar F)
  rwa [show (1:ℝ) - 1/2 = 1/2 by norm_num] at hm

#print axioms Calibrated.witness_loss
end Winter.Cloud

