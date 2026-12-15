import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! The Cauchy projection calculation for the body of affine effects.
We represent a quotient by the strip of thickness one in a chosen coordinate.
All normalizations are explicit. -/
noncomputable section
open scoped Classical
open MeasureTheory Set
namespace Winter.Shadow
variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddHaarMeasure]

def prism (p : V) (S : Set V) : Set V :=
  {w | ∃ v ∈ S, ∃ t ∈ Icc (0 : ℝ) 1, w = v + t • p}

def cylinder (p : V) (r : V →ₗ[ℝ] ℝ) (S : Set V) : Set V :=
  {w | r w ∈ Icc (0 : ℝ) 1 ∧ ∃ v ∈ S, ∃ t : ℝ, w = v + t • p}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem compact_prism {S : Set V} (hs : IsCompact S) (p : V) :
    IsCompact (prism p S) := by
  have he : prism p S = (fun x : V × ℝ => x.1 + x.2 • p) '' (S ×ˢ Icc 0 1) := by
    ext w
    constructor
    · rintro ⟨v,hv,t,ht,rfl⟩
      exact ⟨(v,t),⟨hv,ht⟩,rfl⟩
    rintro ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    exact ⟨v,hv,t,ht,rfl⟩
  rw [he]
  exact (hs.prod isCompact_Icc).image
    (continuous_fst.add (continuous_snd.smul continuous_const))

omit [MeasurableSpace V] [BorelSpace V] in
theorem compact_cylinder {S : Set V} (hs : IsCompact S)
    {p : V} {r : V →ₗ[ℝ] ℝ} (hr : r p = 1) : IsCompact (cylinder p r S) := by
  have he : cylinder p r S = (fun x : V × ℝ => x.1 + (x.2 - r x.1) • p) ''
      (S ×ˢ Icc 0 1) := by
    ext w
    constructor
    · rintro ⟨hw,v,hv,t,rfl⟩
      refine ⟨(v,r (v+t • p)),⟨hv,hw⟩,?_⟩
      simp [hr]
    rintro ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    refine ⟨?_,v,hv,t-r v,rfl⟩
    simpa [hr] using ht
  rw [he]
  exact (hs.prod isCompact_Icc).image
    (continuous_fst.add ((continuous_snd.sub
      (r.continuous_of_finiteDimensional.comp continuous_fst)).smul continuous_const))

theorem transvect (a : V →ₗ[ℝ] ℝ) (v : V) (S : Set V) :
    μ.real (LinearMap.transvection a v '' S) = |1 + a v| * μ.real S := by
  rw [measureReal_def,μ.addHaar_image_linearMap,LinearMap.transvection.det,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

/-- The Jacobian of changing the direction of extrusion, from the
constant function to a nonnegative slack. -/
theorem change_prism {S : Set V} {a : V →ₗ[ℝ] ℝ} {e p : V}
    (ha : ∀ v ∈ S, a v = 0) (he : a e = 1) (hp : 0 ≤ a p) :
    μ.real (prism p S) = a p * μ.real (prism e S) := by
  have hv (v : V) (h : v ∈ S) (t : ℝ) :
      LinearMap.transvection a (p-e) (v+t • e) = v+t • p := by
    simp only [LinearMap.transvection.apply,map_add,map_smul,ha v h,he]
    module
  have hx : prism p S = LinearMap.transvection a (p-e) '' prism e S := by
    ext w
    constructor
    · rintro ⟨v,h,t,ht,rfl⟩
      exact ⟨v+t • e,⟨v,h,t,ht,rfl⟩,hv v h t⟩
    rintro ⟨_,⟨v,h,t,ht,rfl⟩,rfl⟩
    exact ⟨v,h,t,ht,hv v h t⟩
  rw [hx,transvect,map_sub,he,show 1 + (a p - 1) = a p by ring,abs_of_nonneg hp]

/-- Recenter an extrusion to a common quotient coordinate by a shear. -/
theorem recenter {S : Set V} {a r : V →ₗ[ℝ] ℝ} {p : V}
    (ha : ∀ v ∈ S, a v = 0) (hp : 0 < a p) (hr : r p = 1) :
    μ.real (cylinder p r S) = μ.real (prism p S) := by
  let b := (a p)⁻¹ • a - r
  have hb : b p = 0 := by simp [b,hp.ne',hr]
  have hv (v : V) (h : v ∈ S) (t : ℝ) :
      LinearMap.transvection b p (v+t • p) = v+(t-r v) • p := by
    have hz : b v = -r v := by simp [b,ha v h]
    simp only [LinearMap.transvection.apply,map_add,map_smul,hb,hz]
    module
  have hx : cylinder p r S = LinearMap.transvection b p '' prism p S := by
    ext w
    constructor
    · rintro ⟨hw,v,h,t,rfl⟩
      refine ⟨v + r (v+t • p) • p,⟨v,h,_,hw,rfl⟩,?_⟩
      rw [hv v h]
      simp [hr]
    rintro ⟨_,⟨v,h,t,ht,rfl⟩,rfl⟩
    rw [hv v h]
    exact ⟨by simpa [hr] using ht,v,h,_,rfl⟩
  rw [hx,transvect,hb]
  simp

variable (S : Finset I) (a : I → V →ₗ[ℝ] ℝ)
def body : Set V := {u | ∀ i ∈ S, 0 ≤ a i u ∧ a i u ≤ 1}
def pin (i : I) : Set V := body S a ∩ {u | a i u = 0}

omit [MeasurableSpace V] [BorelSpace V] in
theorem compact_pin (hC : IsCompact (body S a)) (i : I) : IsCompact (pin S a i) :=
  hC.inter_right (isClosed_eq (a i).continuous_of_finiteDimensional continuous_const)

def active (p : V) := S.filter fun i => 0 < a i p

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem partition {p : V} (hp : ∀ i ∈ S, 0 ≤ a i p)
    (hne : (active S a p).Nonempty) (r : V →ₗ[ℝ] ℝ) :
    cylinder p r (body S a) = ⋃ i ∈ active S a p, cylinder p r (pin S a i) := by
  ext w
  rw [mem_iUnion₂]
  constructor
  · rintro ⟨hw,v,hv,t,rfl⟩
    obtain ⟨i,hi,hm⟩ := (active S a p).exists_min_image (fun j => a j v / a j p) hne
    obtain ⟨hiS,hip⟩ := Finset.mem_filter.mp hi
    let m := a i v / a i p
    have hm0 : 0 ≤ m := div_nonneg (hv _ hiS).1 hip.le
    refine ⟨i,hi,hw,v - m • p,⟨?_,?_⟩,t+m,by module⟩
    · intro j hj
      simp only [map_sub,map_smul,smul_eq_mul]
      have hle : m * a j p ≤ a j v := by
        rcases (hp j hj).eq_or_lt with h | h
        · rw [← h,mul_zero]; exact (hv j hj).1
        exact (le_div_iff₀ h).mp (hm j (Finset.mem_filter.mpr ⟨hj,h⟩))
      exact ⟨sub_nonneg.mpr hle,(sub_le_self _ (mul_nonneg hm0 (hp j hj))).trans (hv j hj).2⟩
    change a i (v-m • p) = 0
    simp [m,div_mul_cancel₀ _ hip.ne']
  rintro ⟨i,_,hw,v,hv,t,he⟩
  exact ⟨hw,v,hv.1,t,he⟩


/-- The exceptional overlaps lie in honest proper hyperplanes. -/
theorem disjoint_ae {p e : V} (he : ∀ i ∈ S, a i e = 1)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a i ≠ a j) (r : V →ₗ[ℝ] ℝ) :
    (↑(active S a p) : Set I).Pairwise
      (fun i j => AEDisjoint μ (cylinder p r (pin S a i)) (cylinder p r (pin S a j))) := by
  intro i hi j hj hij
  obtain ⟨hi,hpi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hpj⟩ := Finset.mem_filter.mp hj
  let b := a j p • a i - a i p • a j
  have hb : b ≠ 0 := by
    intro h
    have he' := LinearMap.congr_fun h e
    simp only [b,LinearMap.sub_apply,LinearMap.smul_apply,he i hi,he j hj,
      smul_eq_mul,mul_one,LinearMap.zero_apply] at he'
    have heq := sub_eq_zero.mp he'
    apply sep i hi j hj hij
    ext u
    have hu := LinearMap.congr_fun h u
    simp only [b,LinearMap.sub_apply,LinearMap.smul_apply,heq,
      smul_eq_mul,LinearMap.zero_apply] at hu
    exact mul_left_cancel₀ hpi.ne' (sub_eq_zero.mp hu)
  apply measure_mono_null _ (μ.addHaar_submodule (LinearMap.ker b)
    (fun h => hb (LinearMap.ker_eq_top.mp h)))
  rintro w ⟨⟨_,v,⟨hv,hi0⟩,t,ht⟩,_,u,⟨hu,hj0⟩,s,hs⟩
  change a i v = 0 at hi0
  change a j u = 0 at hj0
  have eq := ht.symm.trans hs
  have ei := congrArg (a i) eq
  have ej := congrArg (a j) eq
  simp only [map_add,map_smul,smul_eq_mul,hi0,hj0,zero_add] at ei ej
  have ts : t = s := by
    apply le_antisymm
    · exact (mul_le_mul_iff_left₀ hpj).mp (by linarith [(hv j hj).1])
    · exact (mul_le_mul_iff_left₀ hpi).mp (by linarith [(hu i hi).1])
  subst s
  have eh := add_right_cancel eq
  subst u
  change b w = 0
  rw [ht]
  simp [b,hi0,hj0]
  ring

/-- Cauchy formula in the positive cone of directions. -/
theorem formula {e p : V} (he : ∀ i ∈ S, a i e = 1)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a i ≠ a j)
    (hC : IsCompact (body S a)) (hp : ∀ i ∈ S, 0 ≤ a i p)
    (hne : (active S a p).Nonempty) {r : V →ₗ[ℝ] ℝ} (hr : r p = 1) :
    μ.real (cylinder p r (body S a)) =
      ∑ i ∈ S, a i p * μ.real (prism e (pin S a i)) := by
  have hm (i : I) : IsCompact (cylinder p r (pin S a i)) :=
    compact_cylinder (compact_pin S a hC i) hr
  have hd := disjoint_ae μ S a (p := p) he sep r
  rw [partition S a hp hne r,measureReal_def,measure_biUnion_finset₀ hd
    (fun i _ => (hm i).measurableSet.nullMeasurableSet),
    ENNReal.toReal_sum (fun i _ => (hm i).measure_ne_top)]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.filter_subset (fun i => 0 < a i p) S) ?_)
  · apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    have hz : ∀ v ∈ pin S a i, a i v = 0 := fun v hv => hv.2
    exact (recenter μ hz hi' hr).trans (change_prism μ hz (he i hi) hi'.le)
  · intro i hi hn
    have hz : a i p = 0 := le_antisymm (le_of_not_gt fun h =>
      hn (Finset.mem_filter.mpr ⟨hi,h⟩)) (hp i hi)
    rw [hz,zero_mul]

/-- Under a positive balancing of the slacks, the weighted sum of the
projection volumes is exactly the projection volume along the unit,
with the prescribed scaling. -/
theorem balance {J : Type*} (T : Finset J) (p : J → V) (r : J → V →ₗ[ℝ] ℝ)
    (c : J → ℝ) (b : ℝ) {e : V} (he : ∀ i ∈ S, a i e = 1)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a i ≠ a j)
    (hC : IsCompact (body S a)) (hS : S.Nonempty)
    (hp : ∀ j ∈ T, ∀ i ∈ S, 0 ≤ a i (p j))
    (hne : ∀ j ∈ T, (active S a (p j)).Nonempty)
    (hr : ∀ j ∈ T, r j (p j) = 1) {r₀ : V →ₗ[ℝ] ℝ} (hr₀ : r₀ e = 1)
    (hs : ∀ i ∈ S, ∑ j ∈ T, c j * a i (p j) = b) :
    (∑ j ∈ T, c j * μ.real (cylinder (p j) (r j) (body S a))) =
      b * μ.real (cylinder e r₀ (body S a)) := by
  obtain ⟨u,hu⟩ := hS
  have hu' : (active S a e).Nonempty :=
    ⟨u,Finset.mem_filter.mpr ⟨hu,by rw [he u hu]; norm_num⟩⟩
  rw [formula μ S a he sep hC (fun i hi => (he i hi).symm ▸ zero_le_one) hu' hr₀,
    Finset.mul_sum]
  calc
    _ = ∑ j ∈ T, ∑ i ∈ S, (c j * a i (p j)) * μ.real (prism e (pin S a i)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [formula μ S a he sep hC (hp j hj) (hne j hj) (hr j hj),Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_mul,hs i hi,he i hi,one_mul]

#print axioms formula
#print axioms balance
end Winter.Shadow
