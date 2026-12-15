import WinterTheorem
import WinterPolarFlags
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
Polar invariance of the affine effect extension property for centrally
symmetric polytopes. We work with the actual Euclidean polar and derive
its finite generation from the finite generating set of the original body.
-/
noncomputable section
open Set Module MeasureTheory Filter
open scoped Classical Pointwise RealInnerProductSpace Topology
namespace Winter
open Makai
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} {S T : Finset E}

namespace Makai

theorem polar_neg (hs : -P = P) : -(polar P) = polar P := by
  ext x
  rw [Set.mem_neg]
  have h (x : E) (hx : x ∈ polar P) : -x ∈ polar P := by
    intro y hy
    have hy' : -y ∈ P := by rw [← hs]; exact Set.neg_mem_neg.mpr hy
    simpa using hx (-y) hy'
  exact ⟨fun hx => neg_neg x ▸ h _ hx, h _⟩

theorem symmetric_zero_interior (hc : Convex ℝ P) (hs : -P = P)
    (hi : (interior P).Nonempty) : (0:E) ∈ interior P := by
  obtain ⟨x,hx⟩ := hi
  have hn : -x ∈ interior P := by
    apply interior_maximal (t := -interior P) _ isOpen_interior.neg (Set.neg_mem_neg.mpr hx)
    intro z hz
    rw [← hs,Set.mem_neg]
    exact interior_subset (Set.mem_neg.mp hz)
  simpa using hc.interior.midpoint_mem hn hx

theorem polar_zero_interior (hb : Bornology.IsBounded P) : (0:E) ∈ interior (polar P) := by
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  have h : 0 < |C| + 1 := by positivity
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff]
  refine ⟨(|C| + 1)⁻¹,by positivity,?_⟩
  intro y hy x hx
  rw [Metric.mem_ball,dist_zero_right] at hy
  calc
    ⟪x,y⟫ ≤ ‖x‖ * ‖y‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ (|C| + 1) * (|C| + 1)⁻¹ := mul_le_mul
      ((hC x hx).trans (by linarith [le_abs_self C])) hy.le (norm_nonneg _) h.le
    _ = 1 := mul_inv_cancel₀ h.ne'

variable [FiniteDimensional ℝ E]

theorem bipolar (hc : Convex ℝ P) (hcl : IsClosed P) (h0 : (0:E) ∈ P) :
    polar (polar P) = P := by
  ext x
  refine ⟨fun h => ?_,fun hx y hy => (real_inner_comm x y).trans_le (hy x hx)⟩
  by_contra hn
  obtain ⟨l,c,hl,hx⟩ := geometric_hahn_banach_closed_point hc hcl hn
  have hc' : 0 < c := by simpa using hl 0 h0
  obtain ⟨v,hv⟩ := (InnerProductSpace.toDual ℝ E).surjective l
  have he (y : E) : ⟪y,c⁻¹ • v⟫ = c⁻¹ * l y := by
    rw [real_inner_smul_right,real_inner_comm v y]
    exact congrArg (c⁻¹ * ·) (congrArg (fun p : StrongDual ℝ E => p y) hv)
  have hm : c⁻¹ • v ∈ polar P := by
    intro y hy
    rw [he,inv_mul_le_iff₀ hc',mul_one]
    exact (hl y hy).le
  have := h _ hm
  rw [real_inner_comm,he,inv_mul_le_iff₀ hc',mul_one] at this
  exact hx.not_ge this

theorem polar_compact (h0 : (0:E) ∈ interior P) : IsCompact (polar P) := by
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff] at h0
  obtain ⟨δ,hδ,hd⟩ := h0
  apply (isCompact_closedBall (0:E) (δ / 2)⁻¹).of_isClosed_subset
  · have he : polar P = ⋂ x ∈ P, {y | ⟪x,y⟫ ≤ 1} := by ext; simp [polar]
    rw [he]
    exact isClosed_biInter (fun x _ => isClosed_le (by fun_prop) continuous_const)
  intro y hy
  rw [Metric.mem_closedBall,dist_zero_right]
  by_cases h : y = 0
  · simp only [h,norm_zero]; positivity
  have hn := norm_pos_iff.mpr h
  have hx : (δ / 2 / ‖y‖) • y ∈ Metric.ball (0:E) δ := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      div_mul_cancel₀ _ hn.ne']
    linarith
  have hl := hy _ (hd hx)
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,div_mul_cancel₀ _ hn.ne'] at hl
  rwa [← one_div,le_div_iff₀ (by positivity),mul_comm]

omit [FiniteDimensional ℝ E] in
theorem polar_convex (P : Set E) : Convex ℝ (polar P) := by
  intro x hx y hy a b ha hb hab z hz
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx z hz) ha)
    (mul_le_mul_of_nonneg_left (hy z hz) hb)).trans_eq (by simpa using hab)

omit [FiniteDimensional ℝ E] in
theorem polar_hull (P : Set E) : polar (convexHull ℝ P) = polar P := by
  ext x
  refine ⟨fun h y hy => h y (subset_convexHull ℝ _ hy),fun h y hy => ?_⟩
  exact convexHull_min (show P ⊆ {z | (innerₗ E).flip x z ≤ 1} from h)
    (convex_halfSpace_le ((innerₗ E).flip x).isLinear _) hy

omit [FiniteDimensional ℝ E] in
/-- For a finite list of inequalities the active constraints at an extreme
point uniquely determine the point. The argument also covers unbounded
intersections and does not use a dimension hypothesis. -/
theorem polar_extreme_unique (hP : P.Finite) {u v : E}
    (hu : u ∈ (polar P).extremePoints ℝ) (hv : v ∈ polar P)
    (h : ∀ x ∈ P, ⟪x,u⟫ = 1 → ⟪x,v⟫ = 1) : v = u := by
  let z (t : ℝ) := (1+t) • u - t • v
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ P, ⟪x,z t⟫ ≤ 1 := by
    apply (eventually_all_finite hP).mpr
    intro x hx
    by_cases he : ⟪x,u⟫ = 1
    · exact Eventually.of_forall fun t => by
        simp only [z,inner_sub_right,real_inner_smul_right,he,h x hx he]
        linarith
    have hc : ContinuousAt (fun t => ⟪x,z t⟫) (0:ℝ) := by unfold z; fun_prop
    exact (hc.eventually_lt (continuousAt_const (y := (1:ℝ)))
      (by simpa [z] using (hu.1 x hx).lt_of_ne he)).mono (fun _ ht => ht.le)
  obtain ⟨t,ht,ht'⟩ := ((hn.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    eventually_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht'
  have ht1 : 0 < 1 + t := by positivity
  refine hu.2 hv (show z t ∈ polar P from ht)
    ⟨t/(1+t), (1+t)⁻¹, by positivity,by positivity,?_,?_⟩
  · field_simp; ring
  · unfold z
    rw [smul_sub,smul_smul,smul_smul,inv_mul_cancel₀ ht1.ne',
      one_smul,← div_eq_inv_mul]
    abel

omit [FiniteDimensional ℝ E] in
theorem polar_finite_extreme (hP : P.Finite) : ((polar P).extremePoints ℝ).Finite := by
  let f (u : E) := {x ∈ P | ⟪x,u⟫ = 1}
  have hm : MapsTo f ((polar P).extremePoints ℝ) (𝒫 P) :=
    fun _ _ _ hx => hx.1
  refine hP.powerset.of_injOn hm ?_
  intro u hu v hv he
  exact (polar_extreme_unique hP hu hv.1 fun x hx h => (show x ∈ f v by
    rw [← he]; exact ⟨hx,h⟩).2).symm

/-- A finite generating set of the polar is obtained without being supplied
with a half-space presentation of the primal body. -/
theorem polar_finitely_generated (hP : P.Finite) (hi : (0:E) ∈ interior (convexHull ℝ P)) :
    ∃ T : Finset E, convexHull ℝ (T : Set E) = polar (convexHull ℝ P) := by
  have hk := polar_compact hi
  rw [polar_hull] at hk ⊢
  have hf := polar_finite_extreme hP
  have he := closure_convexHull_extremePoints hk (polar_convex P)
  refine ⟨hf.toFinset,?_⟩
  rwa [hf.coe_toFinset,← (hf.isCompact_convexHull ℝ).isClosed.closure_eq]

omit [FiniteDimensional ℝ E] in
theorem polar_difference (hc : Convex ℝ P) (hs : -P = P) :
    polar (P - P) = (2:ℝ)⁻¹ • polar P := by
  have he : P - P = (2:ℝ) • P := by
    simpa only [sub_eq_add_neg,hs,one_smul,one_add_one_eq_two] using
      (hc.add_smul (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) ≤ 1 by norm_num)).symm
  ext x
  rw [he, Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num), inv_inv]
  constructor
  · intro hx y hy
    rw [real_inner_smul_right]
    simpa only [real_inner_smul_left] using hx _ (smul_mem_smul_set hy)
  intro hx y hy
  obtain ⟨z,hz,rfl⟩ := mem_smul_set.mp hy
  rw [real_inner_smul_left]
  simpa only [real_inner_smul_right] using hx z hz

end Makai

variable [FiniteDimensional ℝ E]

section
variable [MeasurableSpace E] [BorelSpace E]

private theorem W_symmetric (hc : Convex ℝ P) (hs : -P = P) :
    W P = (↑((finrank ℝ E).factorial) : ℝ)^2 * volume.real P *
      (((2:ℝ)⁻¹) ^ finrank ℝ E * volume.real (polar P)) := by
  rw [W,polar_difference hc hs,measureReal_def volume ((2:ℝ)⁻¹ • polar P),
    Measure.addHaar_smul_of_nonneg volume (by norm_num : (0:ℝ) ≤ 2⁻¹), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem W_polar (hc : Convex ℝ P) (hcl : IsClosed P) (h0 : (0:E) ∈ P)
    (hs : -P = P) : W P = W (polar P) := by
  rw [W_symmetric hc hs,W_symmetric (polar_convex P) (polar_neg hs),bipolar hc hcl h0]
  ring
end



/-- Polarity preserves the extension of all affine effects on all nonempty
exposed faces of every full-dimensional origin-symmetric finite hull. -/
theorem extendsEffects_polar_iff (hs : affineSpan ℝ (S : Set E) = ⊤)
    (hsym : -convexHull ℝ (S : Set E) = convexHull ℝ (S : Set E)) :
    ExtendsEffects (convexHull ℝ (S : Set E)) ↔
      ExtendsEffects (polar (convexHull ℝ (S : Set E))) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hc := convex_convexHull ℝ (S : Set E)
  have hk := S.finite_toSet.isCompact_convexHull ℝ
  have h0 := symmetric_zero_interior hc hsym
    (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hs)
  have hq := polar_zero_interior hk.isBounded
  obtain ⟨T,ht⟩ := polar_finitely_generated S.finite_toSet h0
  have ht' : affineSpan ℝ (T : Set E) = ⊤ := by
    apply affineSpan_eq_top_of_nonempty_interior
    rw [ht]
    exact ⟨0,hq⟩
  have hd := bipolar hc hk.isClosed (interior_subset h0)
  have hf := polar_flags h0 hq rfl hd
  rw [← ht, ← flag_equality_iff hs, ← flag_equality_iff ht', ht,
    W_polar hc hk.isClosed (interior_subset h0) hsym, flagCount, flagCount, hf]

theorem extendsEffects_polar_hull_iff (hs : affineSpan ℝ (S : Set E) = ⊤)
    (hsym : -convexHull ℝ (S : Set E) = convexHull ℝ (S : Set E))
    (ht : polar (convexHull ℝ (S : Set E)) = convexHull ℝ (T : Set E)) :
    ExtendsEffects (convexHull ℝ (S : Set E)) ↔ ExtendsEffects (convexHull ℝ (T : Set E)) := by
  rw [← ht]
  exact extendsEffects_polar_iff hs hsym

#print axioms Makai.polar_finitely_generated
#print axioms W_polar
#print axioms extendsEffects_polar_iff
#print axioms extendsEffects_polar_hull_iff
end Winter


