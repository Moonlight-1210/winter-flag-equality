import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
Numerical radius on real normed spaces and the geometry of a slab.
The test uses actual continuous linear endomorphisms and norming pairs.
Completeness, finite dimension, and attainment of a functional norm are
not required for the estimates in this file.
-/
noncomputable section
open Set
open scoped Pointwise
namespace Winter.Numerical
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def tests (T : X →L[ℝ] X) : Set ℝ :=
  {r | ∃ (x : X) (f : StrongDual ℝ X), ‖x‖ = 1 ∧ ‖f‖ = 1 ∧ f x = 1 ∧ r = |f (T x)|}

def radius (T : X →L[ℝ] X) := sSup (tests T)

def index (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : ℝ :=
  sInf {r | ∃ T : X →L[ℝ] X, ‖T‖ = 1 ∧ r = radius T}

theorem test_bound (T : X →L[ℝ] X) : ∀ r ∈ tests T, r ≤ ‖T‖ := by
  rintro _ ⟨x,f,hx,hf,_,rfl⟩
  rw [← Real.norm_eq_abs]
  exact (f.le_opNorm _).trans (by rw [hf,one_mul]; simpa [hx] using T.le_opNorm x)

theorem radius_nonneg (T : X →L[ℝ] X) : 0 ≤ radius T := by
  apply Real.sSup_nonneg
  rintro _ ⟨x,f,_,_,_,rfl⟩
  exact abs_nonneg _

theorem radius_le (T : X →L[ℝ] X) : radius T ≤ ‖T‖ :=
  Real.sSup_le (test_bound T) (norm_nonneg _)

theorem value_le (T : X →L[ℝ] X) {x : X} {f : StrongDual ℝ X}
    (hx : ‖x‖ = 1) (hf : ‖f‖ = 1) (h : f x = 1) :
    |f (T x)| ≤ radius T :=
  le_csSup (show BddAbove (tests T) from ⟨‖T‖,fun _ hr => test_bound T _ hr⟩)
    ⟨x,f,hx,hf,h,rfl⟩

theorem index_nonneg (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    0 ≤ index X := by
  apply Real.sInf_nonneg
  rintro _ ⟨T,_,rfl⟩
  exact radius_nonneg _

theorem index_le (T : X →L[ℝ] X) (h : ‖T‖ = 1) : index X ≤ radius T := by
  unfold index
  refine csInf_le ?_ ⟨T,h,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨A,_,rfl⟩
  exact radius_nonneg _

theorem index_le_one [Nontrivial X] : index X ≤ 1 := by
  let T := ContinuousLinearMap.id ℝ X
  have h : ‖T‖ = 1 := ContinuousLinearMap.norm_id
  exact (index_le T h).trans ((radius_le T).trans_eq h)

theorem lower_index [Nontrivial X] {a : ℝ}
    (h : ∀ T : X →L[ℝ] X, ‖T‖ = 1 → a ≤ radius T) : a ≤ index X := by
  let I := ContinuousLinearMap.id ℝ X
  apply le_csInf
  · exact ⟨radius I,I,ContinuousLinearMap.norm_id,rfl⟩
  rintro _ ⟨T,ht,rfl⟩
  exact h T ht

def saturated (f : StrongDual ℝ X) : Set X := {x | ‖x‖ ≤ 1 ∧ |f x| = 1}

theorem saturated_bound (T : X →L[ℝ] X) {f : StrongDual ℝ X} (hf : ‖f‖ ≤ 1)
    {x : X} (hx : x ∈ saturated f) : |f (T x)| ≤ radius T := by
  have h : 1 ≤ ‖f‖ * ‖x‖ := by
    simpa only [Real.norm_eq_abs,hx.2] using f.le_opNorm x
  have hx' : ‖x‖ = 1 := le_antisymm hx.1 (h.trans
    (by simpa using mul_le_mul_of_nonneg_right hf (norm_nonneg x)))
  have hf' : ‖f‖ = 1 := le_antisymm hf (by simpa [hx'] using h)
  rcases abs_eq (show (0:ℝ) ≤ 1 by norm_num) |>.mp hx.2 with he|he
  · exact value_le T hx' hf' he
  simpa using value_le T (x := -x) (by simp [hx']) hf' (by simp [he])

theorem closure_bound (T : X →L[ℝ] X) {f : StrongDual ℝ X} (hf : ‖f‖ ≤ 1)
    {x : X} (hx : x ∈ closure (convexHull ℝ (saturated f))) :
    |f (T x)| ≤ radius T := by
  let g := f.comp T
  have hm : saturated f ⊆ g ⁻¹' Icc (-(radius T)) (radius T) :=
    fun _ h => abs_le.mp (saturated_bound T hf h)
  exact abs_le.mpr (closure_minimal
    (convexHull_min hm ((convex_Icc _ _).linear_preimage g.toLinearMap))
    (isClosed_Icc.preimage g.continuous) hx)

theorem radius_of_absorption (T : X →L[ℝ] X) {f : StrongDual ℝ X} (hf : ‖f‖ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a)
    (hab : ∀ x : X, ‖x‖ ≤ 1 → a • x ∈ closure (convexHull ℝ (saturated f))) :
    a * ‖f.comp T‖ ≤ radius T := by
  rw [← Real.norm_of_nonneg ha,← norm_smul]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (radius_nonneg _)
  intro x hx
  have hh := closure_bound T hf (hab x hx.le)
  rw [map_smul,map_smul,smul_eq_mul] at hh
  change ‖a * f (T x)‖ ≤ _
  rwa [Real.norm_eq_abs]

section Geometry
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {C : Set V}

private theorem two_points {x y : V} (hx : x ∈ C) (hy : y ∈ C)
    (hc : Convex ℝ C) (hz : (0:V) ∈ C)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) : a • x + b • y ∈ C := by
  have h : a • x + b • y ∈ (a+b) • C := by
    rw [hc.add_smul ha hb]
    exact Set.mem_add.mpr ⟨_,smul_mem_smul_set hx,_,smul_mem_smul_set hy,rfl⟩
  obtain ⟨w,hw,he⟩ := Set.mem_smul_set.mp h
  exact he ▸ hc.smul_mem_of_zero_mem hz hw ⟨add_nonneg ha hb,hs⟩

/-- Intersect the segments from x to z and to -z with the two bounding
hyperplanes. The unused weight in the combination is (q x)^2 / (q z).
This proof works in an unbounded symmetric convex set as well. -/
theorem slab (hc : Convex ℝ C) (hs : ∀ x ∈ C, -x ∈ C) (q : V →ₗ[ℝ] ℝ)
    {z : V} (hz : z ∈ C) (hl : 1 < q z) {x : V} (hx : x ∈ C) (hm : |q x| ≤ 1) :
    (1-(q z)⁻¹) • x ∈ convexHull ℝ {w ∈ C | |q w| = 1} := by
  let l := q z
  let m := q x
  have hl' : 1 < l := hl
  have hm' : -1 ≤ m ∧ m ≤ 1 := abs_le.mp hm
  have hp : 0 < l-m := by linarith
  have hn : 0 < l+m := by linarith
  have h : 0 < l := by linarith
  let p := ((l-1)/(l-m)) • x + ((1-m)/(l-m)) • z
  let n := ((l-1)/(l+m)) • x + ((1+m)/(l+m)) • (-z)
  let U := {w ∈ C | |q w| = 1}
  have hP : p ∈ U := by
    refine ⟨hc hx hz (div_nonneg (by linarith : 0 ≤ l-1) hp.le)
      (div_nonneg (by linarith : 0 ≤ 1-m) hp.le) (by field_simp; ring),?_⟩
    have he : q p = 1 := by
      simp only [p,map_add,map_smul,smul_eq_mul]
      change (l-1)/(l-m) * m + (1-m)/(l-m) * l = 1
      field_simp
      ring
    rw [he,abs_one]
  have hN : n ∈ U := by
    refine ⟨hc hx (hs z hz) (div_nonneg (by linarith : 0 ≤ l-1) hn.le)
      (div_nonneg (by linarith : 0 ≤ 1+m) hn.le) (by field_simp; ring),?_⟩
    have he : q n = -1 := by
      simp only [n,map_add,map_smul,map_neg,smul_eq_mul]
      change (l-1)/(l+m) * m + (1+m)/(l+m) * (-l) = -1
      field_simp
      ring
    rw [he,abs_neg,abs_one]
  have hzero : (0:V) ∈ convexHull ℝ U := by
    have hneg : -p ∈ U := ⟨hs _ hP.1,by rw [map_neg,abs_neg,hP.2]⟩
    let : Invertible (2:ℝ) := invertibleOfNonzero (by norm_num)
    have hh := (convex_convexHull ℝ U).midpoint_mem (subset_convexHull ℝ U hneg)
      (subset_convexHull ℝ U hP)
    simpa using hh
  let a := (l-m)*(1+m)/(2*l)
  let b := (l+m)*(1-m)/(2*l)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hp.le (by linarith)) (by positivity)
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hn.le (by linarith)) (by positivity)
  have hab : a+b ≤ 1 := by
    unfold a b
    rw [← add_div,div_le_one (by positivity)]
    nlinarith [sq_nonneg m]
  have he : a • p + b • n = (1-l⁻¹) • x := by
    have h₁ : a*((l-1)/(l-m)) + b*((l-1)/(l+m)) = 1-l⁻¹ := by
      unfold a b
      field_simp
      ring
    have h₂ : a*((1-m)/(l-m)) = b*((1+m)/(l+m)) := by
      unfold a b
      field_simp
    simp only [p,n,smul_add,smul_smul,smul_neg,h₂,← h₁,add_smul]
    abel
  change (1-l⁻¹) • x ∈ convexHull ℝ U
  rw [← he]
  exact two_points (subset_convexHull ℝ U hP) (subset_convexHull ℝ U hN)
    (convex_convexHull ℝ U) hzero ha hb hab

end Geometry

/-- The two supporting slices absorb an exact fraction of the clipped
ball, even when the deleted constraint has no maximizing point. -/
theorem slab_closure {C : Set X} (hc : Convex ℝ C) (hs : ∀ x ∈ C, -x ∈ C)
    (q : X →ₗ[ℝ] ℝ) {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hnear : ∀ r : ℝ, r < 1/d → ∃ z ∈ C, r < q z)
    {x : X} (hx : x ∈ C) (hm : |q x| ≤ 1) :
    (1-d) • x ∈ closure (convexHull ℝ {w ∈ C | |q w| = 1}) := by
  let U := {w ∈ C | |q w| = 1}
  let V := convexHull ℝ U
  have hsmall : Ioo 0 (1-d) ⊆ (fun t : ℝ => t • x) ⁻¹' closure V := by
    intro t ht
    have hh : d < 1-t := by linarith [ht.2]
    have ht' : 0 < 1-t := hd.trans hh
    obtain ⟨z,hz,hl⟩ := hnear (1/(1-t)) (one_div_lt_one_div_of_lt hd hh)
    have hl' : 1 < q z := lt_trans ((lt_div_iff₀ ht').mpr (by linarith [ht.1])) hl
    have hv : (1-(q z)⁻¹) • x ∈ V := slab hc hs q hz hl' hx hm
    have hneg : (1-(q z)⁻¹) • (-x) ∈ V :=
      slab hc hs q hz hl' (hs _ hx) (by rw [map_neg,abs_neg]; exact hm)
    have hz' : (0:X) ∈ V := by
      let : Invertible (2:ℝ) := invertibleOfNonzero (by norm_num)
      rw [smul_neg] at hneg
      simpa using (convex_convexHull ℝ U).midpoint_mem hneg hv
    have hp : 0 < q z := by linarith
    have hk : t < 1-(q z)⁻¹ := by
      have h : (q z)⁻¹ < 1-t := by
        rw [← one_div,div_lt_iff₀ hp,mul_comm]
        exact (div_lt_iff₀ ht').mp hl
      linarith
    have hp' := ht.1.trans hk
    have hh' := (convex_convexHull ℝ U).smul_mem_of_zero_mem hz' hv
      (show t/(1-(q z)⁻¹) ∈ Icc (0:ℝ) 1 from
        ⟨div_nonneg ht.1.le hp'.le,(div_le_one hp').mpr hk.le⟩)
    rw [smul_smul,div_mul_cancel₀ _ hp'.ne'] at hh'
    exact subset_closure hh'
  have hlim := closure_minimal hsmall
    (isClosed_closure.preimage (show Continuous (fun t : ℝ => t • x) by fun_prop))
  rw [closure_Ioo (show (0:ℝ) ≠ 1-d by linarith)] at hlim
  exact hlim ⟨by linarith,le_rfl⟩

theorem near_norm (f : StrongDual ℝ Y) (hf : ‖f‖ = 1) (t : ℝ) (ht : t < 1) :
    ∃ z : Y, ‖z‖ ≤ 1 ∧ t < f z := by
  obtain ⟨z,hz,he⟩ := f.exists_lt_apply_of_lt_opNorm (ht.trans_eq hf.symm)
  rw [Real.norm_eq_abs,lt_abs] at he
  rcases he with h|h
  · exact ⟨z,hz.le,h⟩
  exact ⟨-z,by simpa using hz.le,by rw [map_neg]; linarith⟩

/-- For an ordinary ball clipped by a norm-one functional, the sharp
factor in the uniform inclusion is 1-d. -/
theorem clipped_ball (f : StrongDual ℝ Y) (hf : ‖f‖ = 1)
    {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    {x : Y} (hx : ‖x‖ ≤ 1) (hm : |f x| ≤ d) :
    (1-d) • x ∈ closure (convexHull ℝ {w : Y | ‖w‖ ≤ 1 ∧ |f w| = d}) := by
  let C := Metric.closedBall (0:Y) 1
  let q := d⁻¹ • f.toLinearMap
  have hq (w : Y) : |q w| = d⁻¹ * |f w| := by
    change |d⁻¹ * f w| = _
    rw [abs_mul,abs_of_pos (inv_pos.mpr hd)]
  have he : {w : Y | ‖w‖ ≤ 1 ∧ |f w| = d} = {w ∈ C | |q w| = 1} := by
    ext w
    simp only [C,mem_ofPred,Metric.mem_closedBall,dist_zero_right,hq,← div_eq_inv_mul,
      div_eq_one_iff_eq hd.ne']
  rw [he]
  refine slab_closure (convex_closedBall _ _) (fun z hz => by simpa using hz) q hd hd'
    ?_ (by simpa using hx) ?_
  · intro r hr
    obtain ⟨z,hz,hz'⟩ := near_norm f hf (r*d) ((lt_div_iff₀ hd).mp hr)
    refine ⟨z,by simpa using hz,?_⟩
    change r < d⁻¹ * f z
    rwa [← div_eq_inv_mul,lt_div_iff₀ hd]
  rw [hq,inv_mul_le_iff₀ hd,mul_one]
  exact hm

section Graph
variable {R : X →L[ℝ] Y} {q : StrongDual ℝ X} {f : StrongDual ℝ Y} {d : ℝ}
    (hnorm : ∀ x : X, ‖x‖ = max ‖R x‖ |q x|)
    (hsurj : Function.Surjective R)
    (hf : ‖f‖ = 1) (hd : 0 < d) (hd' : d < 1)
    (hgraph : ∀ x, f (R x) = d * q x)

include hnorm in
theorem contractive : ‖q‖ ≤ 1 := by
  apply q.opNorm_le_bound zero_le_one
  intro x
  rw [Real.norm_eq_abs,one_mul,hnorm x]
  exact le_max_right _ _

include hnorm hsurj hf hd hd' hgraph in
theorem graph_hull {x : X} (hx : ‖x‖ ≤ 1) :
    (1-d) • x ∈ closure (convexHull ℝ (saturated q)) := by
  let C := R ⁻¹' Metric.closedBall (0:Y) 1
  have hc : Convex ℝ C := (convex_closedBall _ _).linear_preimage R.toLinearMap
  have hsym (z : X) (hz : z ∈ C) : -z ∈ C := by
    simpa [C] using hz
  have he : saturated q = {z ∈ C | |q.toLinearMap z| = 1} := by
    ext z
    change (‖z‖ ≤ 1 ∧ |q z| = 1) ↔ (R z ∈ Metric.closedBall (0:Y) 1 ∧ |q z| = 1)
    rw [hnorm,max_le_iff,Metric.mem_closedBall,dist_zero_right]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩
  rw [he]
  rw [hnorm,max_le_iff] at hx
  refine slab_closure hc hsym q.toLinearMap hd hd' ?_ (by simpa [C] using hx.1) hx.2
  intro r hr
  obtain ⟨z,hz,hz'⟩ := near_norm f hf (r*d) ((lt_div_iff₀ hd).mp hr)
  obtain ⟨y,rfl⟩ := hsurj z
  refine ⟨y,by simpa [C] using hz,?_⟩
  rw [hgraph,mul_comm d] at hz'
  exact lt_of_mul_lt_mul_right hz' hd.le

include hnorm hsurj hf hd hd' hgraph in
/-- Numerical radius detects the distinguished coordinate of the output. -/
theorem graph_radius (T : X →L[ℝ] X) : (1-d) * ‖q.comp T‖ ≤ radius T :=
  radius_of_absorption T (contractive hnorm) (sub_nonneg.mpr hd'.le)
    (fun _ hx => graph_hull hnorm hsurj hf hd hd' hgraph hx)

include hnorm hsurj hf hd hd' hgraph in
/-- If the remaining output is also controlled by the numerical radius,
the numerical index is bounded below by max(d,1-d). -/
theorem graph_index [Nontrivial X]
    (hbase : ∀ T : X →L[ℝ] X, ‖R.comp T‖ ≤ radius T) : max d (1-d) ≤ index X := by
  apply lower_index
  intro T hT
  have hdom : 1 ≤ max ‖R.comp T‖ ‖q.comp T‖ := by
    rw [← hT]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    rw [hnorm]
    have h₁ := (R.comp T).le_opNorm x
    have h₂ := (q.comp T).le_opNorm x
    rw [hx,mul_one] at h₁ h₂
    exact max_le_max h₁ (by rw [← Real.norm_eq_abs]; exact h₂)
  rcases le_max_iff.mp hdom with h|h
  · exact le_trans (max_le hd'.le (by linarith)) (h.trans (hbase T))
  have hq : d * ‖q.comp T‖ ≤ ‖R.comp T‖ := by
    rw [← Real.norm_of_nonneg hd.le,← norm_smul]
    have he : d • q.comp T = f.comp (R.comp T) := by
      ext x
      exact (hgraph _).symm
    rw [he]
    exact (f.opNorm_comp_le _).trans_eq (by rw [hf,one_mul])
  apply max_le
  · exact le_trans (by simpa using mul_le_mul_of_nonneg_left h hd.le)
      (hq.trans (hbase T))
  exact le_trans (by simpa using mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hd'.le))
    (graph_radius hnorm hsurj hf hd hd' hgraph T)

end Graph

#print axioms slab
#print axioms clipped_ball
#print axioms graph_radius
#print axioms graph_index
end Winter.Numerical







