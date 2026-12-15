import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
Volume of a cone in height coordinates by slicing and Haar scaling.
The base need only be compact. Zero-dimensional bases are included.
-/
noncomputable section
open Set Module MeasureTheory
open scoped ENNReal Pointwise
namespace WinterCap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {B : Set E}

/-- Sections over an interval, with arbitrary scalar radius. -/
def sections (B : Set E) (I : Set ℝ) (r : ℝ → ℝ) : Set (ℝ × E) :=
  {p | p.1 ∈ I ∧ p.2 ∈ r p.1 • B}

def cap (B : Set E) : Set (ℝ × E) := sections B (Icc 0 1) id

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem compact_sections (hB : IsCompact B) {I : Set ℝ} (hI : IsCompact I)
    {r : ℝ → ℝ} (hr : Continuous r) : IsCompact (sections B I r) := by
  have he : sections B I r =
      (fun p : ℝ × E => (p.1, r p.1 • p.2)) '' (I ×ˢ B) := by
    ext ⟨t,x⟩
    constructor
    · rintro ⟨ht,hx⟩
      obtain ⟨y,hy,hxy⟩ := mem_smul_set.mp hx
      exact ⟨(t,y),⟨ht,hy⟩,Prod.ext rfl hxy⟩
    · rintro ⟨⟨u,y⟩,⟨ht,hy⟩,he⟩
      rw [← he]
      exact ⟨ht,mem_smul_set.mpr ⟨y,hy,rfl⟩⟩
  rw [he]
  exact (hI.prod hB).image (continuous_fst.prodMk ((hr.comp continuous_fst).smul continuous_snd))

theorem measure_sections (hB : IsCompact B) {I : Set ℝ} (hI : IsCompact I)
    {r : ℝ → ℝ} (hr : Continuous r) (hr' : ∀ t ∈ I, 0 ≤ r t) :
    (volume.prod μ) (sections B I r) =
      ENNReal.ofReal (∫ t in I, r t ^ finrank ℝ E) * μ B := by
  have he : (fun t : ℝ => μ (Prod.mk t ⁻¹' sections B I r)) =
      I.indicator (fun t => ENNReal.ofReal (r t ^ finrank ℝ E) * μ B) := by
    funext t
    by_cases ht : t ∈ I
    · rw [indicator_of_mem ht]
      have hf : Prod.mk t ⁻¹' sections B I r = r t • B := by
        ext x
        simp [sections,ht]
      rw [hf,Measure.addHaar_smul_of_nonneg μ (hr' t ht)]
    · rw [indicator_of_notMem ht]
      simp [sections,ht]
  rw [Measure.prod_apply (compact_sections hB hI hr).measurableSet,he,
    lintegral_indicator hI.measurableSet,
    lintegral_mul_const' _ _ hB.measure_lt_top.ne,
    ofReal_integral_eq_lintegral_ofReal (f := fun t => r t ^ finrank ℝ E)
      ((hr.pow (finrank ℝ E)).continuousOn.integrableOn_compact hI)]
  exact (ae_restrict_mem hI.measurableSet).mono (fun t ht => pow_nonneg (hr' t ht) _)

/-- Normalized height-one cone, product of Lebesgue measure with any additive Haar measure. -/
theorem measure_cap (hB : IsCompact B) :
    (volume.prod μ) (cap B) = μ B / (↑(finrank ℝ E) + 1) := by
  unfold cap
  rw [measure_sections μ hB isCompact_Icc continuous_id (fun _ ht => ht.1),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [id_eq, integral_pow, one_pow, Nat.succ_ne_zero, ne_eq, not_false_eq_true,
    zero_pow, sub_zero]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one]
  simp [ENNReal.div_eq_inv_mul]

theorem measureReal_cap (hB : IsCompact B) :
    (volume.prod μ).real (cap B) = μ.real B / (↑(finrank ℝ E) + 1) := by
  rw [measureReal_def, measure_cap μ hB, ENNReal.toReal_div,
    ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast, ENNReal.toReal_one]
  rfl



variable {X : Type*} {S : Set X} {L : X → E →L[ℝ] ℝ}

/-- The unit ball of the oscillation of a family of evaluations. -/
def widthBall (S : Set X) (L : X → E →L[ℝ] ℝ) : Set E :=
  {u | ∀ x ∈ S, ∀ y ∈ S, L x u - L y u ≤ 1}

/-- The full affine effect body in constant and linear coordinates. -/
def effects (S : Set X) (L : X → E →L[ℝ] ℝ) : Set (ℝ × E) :=
  {p | ∀ x ∈ S, 0 ≤ p.1 + L x p.2 ∧ p.1 + L x p.2 ≤ 1}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem effects_closed : IsClosed (effects S L) := by
  have he : effects S L =
      ⋂ x ∈ S, (fun p : ℝ × E => p.1 + L x p.2) ⁻¹' Icc 0 1 := by
    ext p
    simp only [effects,mem_ofPred_eq,mem_iInter,mem_preimage,mem_Icc]
  rw [he]
  exact isClosed_biInter fun x _ =>
    isClosed_Icc.preimage (continuous_fst.add ((L x).continuous.comp continuous_snd))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem scaled_widthBall {t : ℝ} (ht : 0 < t) {u : E} :
    u ∈ t • widthBall S L ↔ ∀ x ∈ S, ∀ y ∈ S, L x u - L y u ≤ t := by
  rw [mem_smul_set]
  constructor
  · rintro ⟨v,hv,rfl⟩ x hx y hy
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub]
    exact mul_le_of_le_one_right ht.le (hv x hx y hy)
  · intro h
    refine ⟨t⁻¹ • u,?_,smul_inv_smul₀ ht.ne' u⟩
    intro x hx y hy
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,inv_mul_le_iff₀ ht,mul_one]
    exact h x hx y hy

/- Vertical fibres of the actual effect body and the cone have equal
length. The apex at height zero may be discarded even in dimension zero. -/
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fibre_eq (hfin : S.Finite) (hne : S.Nonempty) (u : E) :
    volume ((fun t => (t,u)) ⁻¹' effects S L) =
    volume ((fun t => (t,u)) ⁻¹' cap (widthBall S L)) := by
  obtain ⟨a,ha,hlo⟩ := S.exists_min_image (fun x => L x u) hfin hne
  obtain ⟨b,hb,hhi⟩ := S.exists_max_image (fun x => L x u) hfin hne
  have he : ((fun t => (t,u)) ⁻¹' effects S L) = Icc (-(L a u)) (1-L b u) := by
    ext t
    constructor
    · intro ht
      exact ⟨by linarith [(ht a ha).1],by linarith [(ht b hb).2]⟩
    · rintro ⟨ht,ht'⟩ x hx
      change 0 ≤ t + L x u ∧ t + L x u ≤ 1
      constructor <;> linarith [hlo x hx,hhi x hx]
  have hc : ((fun t => (t,u)) ⁻¹' cap (widthBall S L)) =ᵐ[volume]
      Icc (L b u-L a u) 1 := by
    filter_upwards [(volume : Measure ℝ).ae_ne (0:ℝ)] with t ht
    apply propext
    change (t ∈ Icc (0:ℝ) 1 ∧ u ∈ t • widthBall S L) ↔ _ ∈ Icc _ _
    constructor
    · rintro ⟨⟨ht0,ht1⟩,hu⟩
      exact ⟨(scaled_widthBall (lt_of_le_of_ne ht0 ht.symm)).mp hu b hb a ha,ht1⟩
    · rintro ⟨ht0,ht1⟩
      have hn : 0 ≤ t := by linarith [hlo b hb]
      refine ⟨⟨hn,ht1⟩,(scaled_widthBall (lt_of_le_of_ne hn ht.symm)).mpr ?_⟩
      intro x hx y hy
      linarith [hhi x hx,hlo y hy]
  rw [he,measure_congr hc,Real.volume_Icc,Real.volume_Icc]
  congr 1
  ring

theorem measure_effects (hfin : S.Finite) (hne : S.Nonempty)
    (hB : IsCompact (widthBall S L)) :
    (volume.prod μ) (effects S L) = μ (widthBall S L) / (↑(finrank ℝ E) + 1) := by
  rw [← measure_cap μ hB, cap, Measure.prod_apply_symm effects_closed.measurableSet,
    Measure.prod_apply_symm (compact_sections hB isCompact_Icc continuous_id).measurableSet]
  exact lintegral_congr (fun u => fibre_eq hfin hne u)

theorem measureReal_effects (hfin : S.Finite) (hne : S.Nonempty)
    (hB : IsCompact (widthBall S L)) :
    (volume.prod μ).real (effects S L) = μ.real (widthBall S L) / (↑(finrank ℝ E) + 1) := by
  rw [measureReal_def,measure_effects μ hfin hne hB,ENNReal.toReal_div,
    ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast, ENNReal.toReal_one]
  rfl



/-- The evaluations modulo constants distinguish linear coordinates. -/
def Separates (S : Set X) (L : X → E →L[ℝ] ℝ) : Prop :=
  ∀ u, (∀ x ∈ S, ∀ y ∈ S, L x u = L y u) → u = 0

omit [MeasurableSpace E] [BorelSpace E] in
theorem compact_widthBall (h : Separates S L) : IsCompact (widthBall S L) := by
  let D : E →ₗ[ℝ] (S × S → ℝ) :=
    LinearMap.pi fun p : S × S => (L p.1).toLinearMap - (L p.2).toLinearMap
  have hk : LinearMap.ker D = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    apply h u
    intro x hx y hy
    exact sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hu) (⟨x,hx⟩,⟨y,hy⟩))
  let K : Set (S × S → ℝ) := {w | ∀ p, w p ∈ Icc (-1:ℝ) 1}
  have hc : IsCompact K := isCompact_pi_infinite fun _ => isCompact_Icc
  have he : widthBall S L = D ⁻¹' K := by
    ext u
    constructor
    · intro hu p
      change L p.1 u - L p.2 u ∈ Icc (-1:ℝ) 1
      exact ⟨by linarith [hu _ p.2.property _ p.1.property],hu _ p.1.property _ p.2.property⟩
    · intro hu x hx y hy
      exact (hu (⟨x,hx⟩,⟨y,hy⟩)).2
  rw [he]
  exact (LinearMap.isClosedEmbedding_of_injective hk).isCompact_preimage hc

omit [MeasurableSpace E] [BorelSpace E] in
theorem compact_effects (hne : S.Nonempty) (h : Separates S L) : IsCompact (effects S L) := by
  let D : (ℝ × E) →ₗ[ℝ] (S → ℝ) :=
    LinearMap.pi fun p : S =>
      LinearMap.fst ℝ ℝ E + (L p).toLinearMap.comp (LinearMap.snd ℝ ℝ E)
  have hk : LinearMap.ker D = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨t,u⟩ hu
    have hl (x : X) (hx : x ∈ S) : t + L x u = 0 :=
      congrFun (LinearMap.mem_ker.mp hu) ⟨x,hx⟩
    have h0 := h u (fun x hx y hy => by linarith [hl x hx,hl y hy])
    obtain ⟨x,hx⟩ := hne
    have ht : t = 0 := by simpa [h0] using hl x hx
    exact Prod.ext ht h0
  let K : Set (S → ℝ) := {w | ∀ x, w x ∈ Icc (0:ℝ) 1}
  have hc : IsCompact K := isCompact_pi_infinite fun _ => isCompact_Icc
  have he : effects S L = D ⁻¹' K := by
    ext u
    exact ⟨fun hu x => hu _ x.property,fun hu x hx => hu ⟨x,hx⟩⟩
  rw [he]
  exact (LinearMap.isClosedEmbedding_of_injective hk).isCompact_preimage hc

theorem effects_volume (hfin : S.Finite) (hne : S.Nonempty) (h : Separates S L) :
    (volume.prod μ).real (effects S L) = μ.real (widthBall S L) / (↑(finrank ℝ E) + 1) :=
  measureReal_effects μ hfin hne (compact_widthBall h)

#print axioms measure_cap
#print axioms measure_sections
#print axioms measure_effects
#print axioms compact_effects
#print axioms effects_volume
end WinterCap
