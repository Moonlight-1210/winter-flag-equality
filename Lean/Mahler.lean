import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
One-dimensional normal fibres in the flag bound for Makai volume.
For a fixed tangential functional on a facet, a is its width.
The functions g and k are the losses at the lower and upper ends.
The sublevel hypothesis below states the closed-interval property of a
continuous coercive convex function. The file does not assume the flag bound.
-/
noncomputable section
open MeasureTheory Set
namespace Makai

/-- The normal fibre of a width sublevel set, weighted by the height
of the minimizing vertex. In a polytope, that height is g' almost everywhere. -/
def fibre (a r : ℝ) (g k : ℝ → ℝ) : ℝ :=
  ∫ t in {t | a + g t + k t ≤ r}, deriv g t

def IntervalShape (a r : ℝ) (g k : ℝ → ℝ) : Prop :=
  {t | a + g t + k t ≤ r} = (∅ : Set ℝ) ∨
  ∃ l u : ℝ, l ≤ u ∧ {t | a + g t + k t ≤ r} = Icc l u ∧ a + g u + k u = r

theorem fibre_identity {a r l u : ℝ} {g k : ℝ → ℝ}
    (hlu : l ≤ u) (hI : {t | a + g t + k t ≤ r} = Icc l u)
    (hu : a + g u + k u = r) (hac : AbsolutelyContinuousOnInterval g l u) :
    fibre a r g k + g l + k u = r - a := by
  have hf : fibre a r g k = g u - g l := by
    unfold fibre
    rw [hI, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hlu, hac.integral_deriv_eq_sub]
  linarith

theorem fibre_bound {a r : ℝ} {g k : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ g t) (hk : ∀ t, 0 ≤ k t)
    (hac : ∀ l u, AbsolutelyContinuousOnInterval g l u)
    (hshape : IntervalShape a r g k) :
    fibre a r g k ≤ max (r - a) 0 := by
  rcases hshape with he | ⟨l, u, hlu, hI, hu⟩
  · unfold fibre
    rw [he, setIntegral_empty]
    exact le_max_right _ _
  · have h := fibre_identity hlu hI hu (hac l u)
    exact le_trans (by linarith [hg l, hk u] : fibre a r g k ≤ r - a) (le_max_left _ _)

/-- If one normal translate has both extreme values in the facet, the
normal integral is sharp at every radius larger than the facet width. -/
theorem fibre_exact {a r : ℝ} {g k : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ g t) (hk : ∀ t, 0 ≤ k t)
    (hmg : Monotone g) (hmk : Antitone k)
    (hac : ∀ l u, AbsolutelyContinuousOnInterval g l u)
    (hshape : IntervalShape a r g k) (har : a < r)
    (hzero : ∃ t, g t = 0 ∧ k t = 0) :
    fibre a r g k = r - a := by
  obtain ⟨t, ht, ht'⟩ := hzero
  have hmem : t ∈ {t | a + g t + k t ≤ r} := by
    change a + g t + k t ≤ r
    linarith
  rcases hshape with he | ⟨l, u, hlu, hI, hu⟩
  · rw [he] at hmem
    exact False.elim hmem
  · rw [hI] at hmem
    have h := fibre_identity hlu hI hu (hac l u)
    linarith [hmg hmem.1, hmk hmem.2, hg l, hk u]

/-- If the two extremal vertices both miss the facet at some translate,
an entire nonempty interval of radii misses the fibre. -/
theorem missing_radii {a : ℝ} {g k : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ g t) (hk : ∀ t, 0 ≤ k t)
    (hmg : Monotone g) (hmk : Antitone k)
    (hbad : ∃ t, 0 < g t ∧ 0 < k t) :
    ∃ b : ℝ, a < b ∧ ∀ r ∈ Ioo a b, fibre a r g k = 0 ∧ 0 < r - a := by
  obtain ⟨t, ht, ht'⟩ := hbad
  refine ⟨a + min (g t) (k t), by linarith [lt_min ht ht'], ?_⟩
  intro r hr
  obtain ⟨hra, hrb⟩ := hr
  have he : {s | a + g s + k s ≤ r} = (∅ : Set ℝ) := by
    apply eq_empty_of_forall_notMem
    intro s hs
    change a + g s + k s ≤ r at hs
    rcases le_total s t with h | h
    · linarith [min_le_right (g t) (k t), hmk h, hg s]
    · linarith [min_le_left (g t) (k t), hmg h, hk s]
  refine ⟨?_, sub_pos.mpr hra⟩
  unfold fibre
  rw [he, setIntegral_empty]

/-- Exact formula for a two-level facet. The minima of the two layers
are 0 and -t, and the maxima are a and b-t. Heights are normalized to one. -/
def twoLevel (a b : ℝ) : ℝ :=
  ∫ t : ℝ, if 0 < t ∧ max a (b-t) + max 0 t ≤ 1 then (1 : ℝ) else 0

theorem twoLevel_exact (a b : ℝ) :
    twoLevel a b = if b ≤ 1 then max (1-a) 0 else 0 := by
  unfold twoLevel
  by_cases hb : b ≤ 1
  · rw [if_pos hb]
    have hfun : (fun t : ℝ => if 0 < t ∧ max a (b-t) + max 0 t ≤ 1
        then (1 : ℝ) else 0) = (Ioc (0 : ℝ) (1-a)).indicator (fun _ => (1 : ℝ)) := by
      funext t
      have hv : (0 < t ∧ max a (b-t) + max 0 t ≤ 1) ↔ t ∈ Ioc (0 : ℝ) (1-a) := by
        constructor
        · rintro ⟨ht, hh⟩
          exact ⟨ht, by linarith [le_max_left a (b-t), le_max_right 0 t]⟩
        · rintro ⟨ht, hh⟩
          refine ⟨ht, ?_⟩
          rw [max_eq_right ht.le, ← le_sub_iff_add_le, max_le_iff]
          constructor <;> linarith
      simp only [hv, Set.indicator]
    rw [hfun, integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc]
    simp
  · rw [if_neg hb]
    have hfun : (fun t : ℝ => if 0 < t ∧ max a (b-t) + max 0 t ≤ 1
        then (1 : ℝ) else 0) = fun _ => (0 : ℝ) := by
      funext t
      apply if_neg
      rintro ⟨_, hh⟩
      linarith [le_max_right a (b-t), le_max_right 0 t]
    rw [hfun, integral_zero]

theorem twoLevel_sharp_iff (a b : ℝ) (ha : 0 ≤ a) :
    (∀ s : ℝ, 0 < s → twoLevel (s*a) (s*b) = max (1-s*a) 0) ↔ b ≤ a := by
  constructor
  · intro h
    by_contra! hba
    obtain ⟨c, hac, hcb⟩ := exists_between hba
    have hc := lt_of_le_of_lt ha hac
    have h1 : 1 < (1/c)*b := by rw [one_div, lt_inv_mul_iff₀ hc]; linarith
    have h2 : (1/c)*a < 1 := by rw [one_div, inv_mul_lt_iff₀ hc]; linarith
    have he := h (1/c) (one_div_pos.mpr hc)
    rw [twoLevel_exact, if_neg (not_le.mpr h1)] at he
    linarith [le_max_left (1-(1/c)*a) 0]
  · intro h s hs
    rw [twoLevel_exact]
    split
    · rfl
    · rename_i hh
      exact (max_eq_right (by linarith [mul_le_mul_of_nonneg_left h hs.le] :
        1 - s*a ≤ 0)).symm


/-- A witness consists of two points on opposite sides of the entire
range of the objective on F. No uniqueness of the two points is needed. -/
def Miss {E : Type*} (P F : E → Prop) (f : E → ℝ) : Prop :=
  ∃ u v : E, P u ∧ P v ∧ ¬ F u ∧ ¬ F v ∧
    ∀ x : E, P x → F x → f u < f x ∧ f x < f v

abbrev R4 := ℝ × ℝ × ℝ × ℝ

def pathBody (x : R4) : Prop :=
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧
  x.1 + x.2.1 ≤ 1 ∧ x.2.1 + x.2.2.1 ≤ 1 ∧ x.2.2.1 + x.2.2.2 ≤ 1

def cycleBody (x : R4) : Prop := pathBody x ∧ x.1 + x.2.2.2 ≤ 1
def middle (x : R4) : Prop := x.2.1 + x.2.2.1 = 1
def pathTest (x : R4) := x.1 + x.2.2.2 + (x.2.1 + x.2.2.1) / 2
def cycleTest (x : R4) := x.1 - x.2.2.2 + (x.2.1 - x.2.2.1) / 2

theorem path_obstruction : Miss pathBody middle pathTest := by
  refine ⟨(0,0,0,0), (1,0,0,1), ?_, ?_, ?_, ?_, ?_⟩
  · simp [pathBody]
  · simp [pathBody]
  · simp [middle]
  · simp [middle]
  · intro x hx hF
    obtain ⟨_, _, _, _, _, _, _⟩ := hx
    unfold middle at hF
    simp only [pathTest]
    constructor <;> linarith

theorem cycle_obstruction : Miss cycleBody middle cycleTest := by
  refine ⟨(0,0,0,1), (1,0,0,0), ?_, ?_, ?_, ?_, ?_⟩
  · simp [cycleBody, pathBody]
  · simp [cycleBody, pathBody]
  · simp [middle]
  · simp [middle]
  · intro x hx hF
    obtain ⟨⟨_, _, _, _, _, _, _⟩, _⟩ := hx
    unfold middle at hF
    simp only [cycleTest]
    constructor <;> linarith

/-- A finite ranked recursion. The geometric input at each nonterminal
face is an upper bound on its weight by the sum over the facets.
The flag count is additive at each nonterminal face. -/
structure FaceData (Q : Type*) where
  dim : Q → ℕ
  facets : Q → Finset Q
  W : Q → ℝ
  flags : Q → ℝ
  rank : ∀ q, ∀ f ∈ facets q, dim f < dim q
  base : ∀ q, dim q = 0 → W q = flags q
  local_bound : ∀ q, 0 < dim q → W q ≤ ∑ f ∈ facets q, W f
  flag_count : ∀ q, 0 < dim q → flags q = ∑ f ∈ facets q, flags f

namespace FaceData
variable {Q : Type*} (D : FaceData Q)
def deficit (q : Q) : ℝ := D.flags q - D.W q

theorem recurrence (q : Q) (hq : 0 < D.dim q) :
    D.deficit q = (∑ f ∈ D.facets q, D.deficit f) +
      ((∑ f ∈ D.facets q, D.W f) - D.W q) := by
  unfold deficit
  rw [D.flag_count q hq, Finset.sum_sub_distrib]
  ring

theorem bound (q : Q) : D.W q ≤ D.flags q := by
  by_cases h : D.dim q = 0
  · exact (D.base q h).le
  · have hq := Nat.pos_of_ne_zero h
    rw [D.flag_count q hq]
    exact (D.local_bound q hq).trans
      (Finset.sum_le_sum (fun f hf => bound f))
termination_by D.dim q
decreasing_by exact D.rank _ _ hf

theorem equality_iff (q : Q) (hq : 0 < D.dim q) :
    D.W q = D.flags q ↔
      D.W q = ∑ f ∈ D.facets q, D.W f ∧
        ∀ f ∈ D.facets q, D.W f = D.flags f := by
  have hle : ∀ f ∈ D.facets q, D.W f ≤ D.flags f := fun f _ => D.bound f
  rw [D.flag_count q hq, ← Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro h
    have h1 := D.local_bound q hq
    have h2 := Finset.sum_le_sum hle
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    exact h₁.trans h₂

/-- Sum of descendant deficits after exactly n facet steps, with a
zero-dimensional face retained on all further steps. -/
def descendantLoss : ℕ → Q → ℝ
  | 0, q => D.deficit q
  | n+1, q => if D.dim q = 0 then D.deficit q else
    ∑ f ∈ D.facets q, descendantLoss n f

theorem propagation (n : ℕ) (q : Q) : D.descendantLoss n q ≤ D.deficit q := by
  induction n generalizing q with
  | zero => exact le_rfl
  | succ n ih =>
    rw [descendantLoss]
    split
    · exact le_rfl
    · rename_i hn
      have hq := Nat.pos_of_ne_zero hn
      have hsum : (∑ f ∈ D.facets q, D.descendantLoss n f) ≤
          ∑ f ∈ D.facets q, D.deficit f := Finset.sum_le_sum fun f _ => ih f
      exact hsum.trans (by linarith [D.recurrence q hq, D.local_bound q hq])
end FaceData

#print axioms fibre_identity
#print axioms fibre_bound
#print axioms fibre_exact
#print axioms missing_radii
#print axioms twoLevel_exact
#print axioms twoLevel_sharp_iff
#print axioms path_obstruction
#print axioms cycle_obstruction
#print axioms FaceData.bound
#print axioms FaceData.equality_iff
#print axioms FaceData.propagation
/-- A family of facet-normal profiles with tangential parameter in Y.
These are elementary hypotheses on the width and gaps, before any
inequality or equality criterion is known. -/
structure Profile (Y : Type*) [TopologicalSpace Y] [SMul ℝ Y] where
  a : Y → ℝ
  g : Y → ℝ → ℝ
  k : Y → ℝ → ℝ
  an : ∀ y, 0 ≤ a y
  gn : ∀ y t, 0 ≤ g y t
  kn : ∀ y t, 0 ≤ k y t
  gm : ∀ y, Monotone (g y)
  km : ∀ y, Antitone (k y)
  gc : ∀ y, Continuous (g y)
  kc : ∀ y, Continuous (k y)
  ac : ∀ y l u, AbsolutelyContinuousOnInterval (g y) l u
  zeros : ∀ y, (∃ s, g y s = 0) ∧ (∃ s, k y s = 0)
  shape : ∀ y, IntervalShape (a y) 1 (g y) (k y)
  ca : Continuous a
  cg : ∀ t, Continuous fun y => g y t
  ck : ∀ t, Continuous fun y => k y t
  sa : ∀ (c : ℝ), 0 < c → ∀ y, a (c • y) = c * a y
  sg : ∀ (c : ℝ), 0 < c → ∀ y t, g (c • y) (c*t) = c * g y t
  sk : ∀ (c : ℝ), 0 < c → ∀ y t, k (c • y) (c*t) = c * k y t

namespace Profile
variable {Y : Type*} [TopologicalSpace Y] [SMul ℝ Y] (A : Profile Y)
def weight (y : Y) := fibre (A.a y) 1 (A.g y) (A.k y)
def cap (y : Y) := max (1 - A.a y) 0
def Covered : Prop := ∀ y t, A.g y t = 0 ∨ A.k y t = 0

theorem weight_le : A.weight ≤ A.cap :=
  fun y => fibre_bound (A.gn y) (A.kn y) (A.ac y) (A.shape y)

theorem weight_eq_of_covered (hc : A.Covered) : A.weight = A.cap := by
  funext y
  by_cases h : A.a y < 1
  · obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := A.zeros y
    obtain ⟨u, hu⟩ := intermediate_value_univ₂ (A.gc y) (A.kc y)
      (hs.le.trans (A.kn y s)) (ht.le.trans (A.gn y t))
    have hz : ∃ r, A.g y r = 0 ∧ A.k y r = 0 := by
      refine ⟨u, ?_⟩
      rcases hc y u with hg | hk
      · exact ⟨hg, hu.symm.trans hg⟩
      · exact ⟨hu.trans hk, hk⟩
    unfold weight cap
    rw [max_eq_left (sub_nonneg.mpr h.le)]
    exact fibre_exact (A.gn y) (A.kn y) (A.gm y) (A.km y) (A.ac y) (A.shape y) h hz
  · have hW := A.weight_le y
    have hn : 0 ≤ A.weight y := by
      unfold weight fibre
      exact integral_nonneg (fun _ => (A.gm y).deriv_nonneg)
    have hz : A.cap y = 0 := max_eq_right (by linarith)
    exact le_antisymm hW (hz.le.trans hn)

/-- At a strict failure, homogeneity and continuity produce a nonempty
open set of tangential parameters where the fibre is empty. -/
theorem strict_open (hc : ¬ A.Covered) :
    ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, A.weight y < A.cap y := by
  unfold Covered at hc
  push Not at hc
  obtain ⟨y,t,hg,hk⟩ := hc
  have hg' := lt_of_le_of_ne (A.gn y t) (Ne.symm hg)
  have hk' := lt_of_le_of_ne (A.kn y t) (Ne.symm hk)
  obtain ⟨c,hac,hc⟩ := exists_between
    (lt_add_of_pos_right (A.a y) (lt_min hg' hk'))
  have hc0 := lt_of_le_of_lt (A.an y) hac
  have hs : 0 < 1/c := one_div_pos.mpr hc0
  let r := (1/c)*t
  let U : Set Y := {z | A.a z < 1} ∩ {z | 1 < A.a z + A.g z r} ∩
    {z | 1 < A.a z + A.k z r}
  refine ⟨U, ?_, ?_, ?_⟩
  · exact ((isOpen_lt A.ca continuous_const).inter
      (isOpen_lt continuous_const (A.ca.add (A.cg r)))).inter
      (isOpen_lt continuous_const (A.ca.add (A.ck r)))
  · refine ⟨(1/c) • y, ?_⟩
    simp only [U, r, mem_inter_iff, mem_ofPred_eq, A.sa _ hs, A.sg _ hs, A.sk _ hs]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [one_div, inv_mul_lt_iff₀ hc0]
      linarith
    · rw [← mul_add, one_div, lt_inv_mul_iff₀ hc0]
      linarith [min_le_left (A.g y t) (A.k y t)]
    · rw [← mul_add, one_div, lt_inv_mul_iff₀ hc0]
      linarith [min_le_right (A.g y t) (A.k y t)]
  · rintro z ⟨⟨ha,hg1⟩,hk1⟩
    change 1 < A.a z + A.g z r at hg1
    change 1 < A.a z + A.k z r at hk1
    have he : {s | A.a z + A.g z s + A.k z s ≤ 1} = (∅ : Set ℝ) := by
      apply eq_empty_of_forall_notMem
      intro s hm
      change A.a z + A.g z s + A.k z s ≤ 1 at hm
      rcases le_total s r with hl | hr
      · linarith [A.km z hl, A.gn z s]
      · linarith [A.gm z hr, A.kn z s]
    unfold weight fibre cap
    rw [he, setIntegral_empty]
    exact lt_of_lt_of_le (sub_pos.mpr ha) (le_max_left _ _)

variable [MeasurableSpace Y] {μ : Measure Y}

theorem integrated_bound (hf : Integrable A.weight μ) (hh : Integrable A.cap μ) :
    (∫ y, A.weight y ∂μ) ≤ ∫ y, A.cap y ∂μ :=
  integral_mono hf hh A.weight_le

theorem integrated_equality_iff [μ.IsOpenPosMeasure] (hf : Integrable A.weight μ)
    (hh : Integrable A.cap μ) :
    (∫ y, A.weight y ∂μ) = (∫ y, A.cap y ∂μ) ↔ A.Covered := by
  constructor
  · intro he
    by_contra hbad
    obtain ⟨U,ho,hU,hl⟩ := A.strict_open hbad
    have hae := (integral_eq_iff_of_ae_le hf hh
      (Filter.Eventually.of_forall A.weight_le)).mp he
    have hn : μ {y | ¬ A.weight y = A.cap y} = 0 := ae_iff.mp hae
    exact ho.measure_ne_zero μ hU (measure_mono_null (fun y hy => (hl y hy).ne) hn)
  · intro hc
    rw [A.weight_eq_of_covered hc]

/-- The integrated loss is additive over a finite family of normal
charts. Positive weights include the facet areas and the common
normalization factor. Geometric identifications with volumes are external. -/
theorem weighted_recurrence {ι : Type*} (S : Finset ι) (A : ι → Profile Y)
    (c : ι → ℝ) [μ.IsOpenPosMeasure]
    (hc : ∀ i ∈ S, 0 < c i)
    (hf : ∀ i ∈ S, Integrable (A i).weight μ)
    (hh : ∀ i ∈ S, Integrable (A i).cap μ) :
    (∑ i ∈ S, c i * ∫ y, (A i).weight y ∂μ) ≤
      (∑ i ∈ S, c i * ∫ y, (A i).cap y ∂μ) ∧
    ((∑ i ∈ S, c i * ∫ y, (A i).weight y ∂μ) =
      (∑ i ∈ S, c i * ∫ y, (A i).cap y ∂μ) ↔ ∀ i ∈ S, (A i).Covered) := by
  have hle : ∀ i ∈ S, c i * (∫ y, (A i).weight y ∂μ) ≤
      c i * (∫ y, (A i).cap y ∂μ) := fun i hi =>
    mul_le_mul_of_nonneg_left ((A i).integrated_bound (hf i hi) (hh i hi)) (hc i hi).le
  refine ⟨Finset.sum_le_sum hle, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro he i hi
    exact ((A i).integrated_equality_iff (hf i hi) (hh i hi)).mp
      (mul_left_cancel₀ (hc i hi).ne' (he i hi))
  · intro h i hi
    rw [(A i).weight_eq_of_covered (h i hi)]

end Profile
#print axioms Profile.weighted_recurrence

#print axioms Profile.integrated_bound
#print axioms Profile.integrated_equality_iff
end Makai



