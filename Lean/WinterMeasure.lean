import WinterContent
import WinterPyramids
import WinterPyramidMeasure
import WinterDualMeasure

noncomputable section
open scoped Classical
open MeasureTheory Set Module Winter.DualSpace
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F G : Finset L}

theorem cone_point (A : Cloud L) (S : Finset L) {x : L} :
    A.evalCone S {x} = segment ℝ 0 (A.ev S x) := by
  simp [evalCone,convexHull_pair]

def dualValue (v : A.Space S) : StrongDual ℝ (A.Space S) →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).toLinearMap

theorem cone_flat (h : A.MaxFace F S) {y} (hy : y ∈ A.evalCone S F) :
    y (A.axis S F) = 0 := by
  have hz (i) (hi : i ∈ F) : A.valAt S i (A.axis S F) = 0 :=
    (at_axis h (h.1.1 hi)).trans ((A.sl h).2.1 i hi)
  have hm := evalCone_nonneg hy (u := -A.axis S F) (fun i hi => by simp [ev_apply,hz i hi])
  rw [map_neg] at hm
  exact le_antisymm (neg_nonneg.mp hm) (evalCone_nonneg hy (fun i hi => (hz i hi).ge))

theorem cone_side (h : A.MaxFace F S) (hg : G ⊆ S)
    {y} (hy : y ∈ A.evalCone S G) : 0 ≤ y (A.axis S F) := by
  apply evalCone_nonneg hy
  intro i hi
  rw [ev_apply,at_axis h (hg hi)]
  by_cases he : i ∈ F
  · exact ((A.sl h).2.1 _ he).ge
  exact ((A.sl h).2.2 _ (hg hi) he).le

/-- An apex ray hits two distinct visible facets only on a proper
linear hyperplane, expressed by equality of two slack ratios. -/
theorem pyramid_ae (μ : Measure (StrongDual ℝ (A.Space S))) [μ.IsAddHaarMeasure]
    (h : A.MaxFace F S) (k : A.MaxFace G S) (hfg : F ≠ G)
    {x : L} (hx : x ∈ S) (hf : x ∉ F) (hg : x ∉ G) :
    AEDisjoint μ (A.pyramid S x F) (A.pyramid S x G) := by
  let u := A.axis S F
  let v := A.axis S G
  let a := A.slack F S x
  let b := A.slack G S x
  have ha : 0 < a := (A.sl h).2.2 x hx hf
  have hb : 0 < b := (A.sl k).2.2 x hx hg
  have ax : A.ev S x u = a := at_axis h hx
  have bx : A.ev S x v = b := at_axis k hx
  let f := b • dualValue u - a • dualValue v
  have eq (w : StrongDual ℝ (A.Space S)) : f w = b * w u - a * w v := rfl
  have hne : f ≠ 0 := by
    intro hz
    have hn : ¬ F ⊆ G := fun H => hfg (Finset.Subset.antisymm H
      (h.2.2 G k.1 H k.2.1))
    obtain ⟨j,hj,hjn⟩ := Finset.not_subset.mp hn
    have hu : A.ev S j u = 0 := (at_axis h (h.1.1 hj)).trans ((A.sl h).2.1 j hj)
    have hv : 0 < A.ev S j v :=
      (at_axis k (h.1.1 hj)).symm ▸ (A.sl k).2.2 _ (h.1.1 hj) hjn
    have h0 := eq (A.ev S j)
    rw [hz,LinearMap.zero_apply,hu,mul_zero] at h0
    linarith [mul_pos ha hv]
  apply measure_mono_null _ (μ.addHaar_submodule (LinearMap.ker f)
    (fun h' => hne (LinearMap.ker_eq_top.mp h')))
  rintro z ⟨⟨s,hs,w,hw,he⟩,t,ht,y,hy,hd⟩
  have hu : w u = 0 := cone_flat h hw
  have hv : y v = 0 := cone_flat k hy
  have hwu : 0 ≤ y u := cone_side h k.1.1 hy
  have hyv : 0 ≤ w v := cone_side k h.1.1 hw
  have zu : z u = (1-s)*a := by rw [he]; simp [ax,hu]
  have zv : z v = (1-t)*b := by rw [hd]; simp [bx,hv]
  have zu' : z u = (1-t)*a + t * y u := by rw [hd]; simp [ax]
  have zv' : z v = (1-s)*b + s * w v := by rw [he]; simp [bx]
  have ht' : s = t := by
    have h1 : 1-t ≤ 1-s := (mul_le_mul_iff_left₀ ha).mp (by linarith [mul_nonneg ht.1 hwu])
    have h2 : 1-s ≤ 1-t := (mul_le_mul_iff_left₀ hb).mp (by linarith [mul_nonneg hs.1 hyv])
    linarith
  change f z = 0
  rw [eq,zu,zv,ht']
  ring



variable {r : A.Space S →ₗ[ℝ] ℝ}

def liftDual (h : A.MaxFace F S) (hr : r (A.axis S F) = 1) :
    StrongDual ℝ (A.Space F) →ₗ[ℝ] StrongDual ℝ (A.Space S) :=
  (transpose (facetCoord h hr)).toLinearMap.comp (LinearMap.inr ℝ _ _)

theorem lift_eval (h : A.MaxFace F S) (hr : r (A.axis S F) = 1)
    {i} (hi : i ∈ F) :
    liftDual h hr (A.ev F i) = A.ev S i := by
  apply ContinuousLinearMap.ext
  intro v
  change 0 * r v + A.valAt F i (A.restrictFace h.1.1 v) = A.valAt S i v
  rw [zero_mul,zero_add,at_restrict h.1.1 hi]

theorem lift_cone (h : A.MaxFace F S) (hr : r (A.axis S F) = 1) :
    liftDual h hr '' A.evalCone F F = A.evalCone S F := by
  rw [evalCone,LinearMap.image_convexHull,image_insert_eq,map_zero,image_image]
  have he : (fun x => liftDual h hr (A.ev F x)) '' (↑F : Set L) = A.ev S '' (F : Set L) :=
    image_congr fun _ hi => lift_eval h hr hi
  rw [he]
  rfl

theorem tile_in_chart (h : A.MaxFace F S) (hr : r (A.axis S F) = 1) (x : L) :
    A.pyramid S x F = Chart.pyramid (transpose (facetCoord h hr)).symm
      (A.evalCone F F) (A.ev S x) := by
  ext z
  constructor
  · rintro ⟨t,ht,y,hy,he⟩
    rw [← lift_cone h hr] at hy
    obtain ⟨v,hv,rfl⟩ := hy
    exact ⟨t,ht,v,hv,he⟩
  rintro ⟨t,ht,y,hy,he⟩
  exact ⟨t,ht,liftDual h hr y,(lift_cone h hr) ▸ mem_image_of_mem _ hy,he⟩

theorem compact_pyramid (h : A.MaxFace F S) (x : L) : IsCompact (A.pyramid S x F) := by
  obtain ⟨R,hR⟩ := A.coordinates S
  rw [tile_in_chart h (hR F (mem_facets.mpr h))]
  exact Chart.compact_pyramid _ _ (A.evalCone_compact F F)

theorem read_axis (h : A.MaxFace F S) (hr : r (A.axis S F) = 1)
    {x : L} (hx : x ∈ S) :
    ((transpose (facetCoord h hr)).symm (A.ev S x)).1 = A.slack F S x := by
  have he : facetCoord h hr (A.axis S F) = (1,0) := Prod.ext hr (restrict_axis h)
  change A.ev S x ((facetCoord h hr).symm (1,0)) = _
  rw [← he,LinearEquiv.symm_apply_apply,ev_apply,at_axis h hx]

/-- The auxiliary dual Haar measure is fixed by the pairing, never
chosen to force a prescribed volume. -/
def dualHaar (A : Cloud L) (S : Finset L) : Measure (StrongDual ℝ (A.Space S)) :=
  (exists_dual (A.haar S)).choose

instance dualHaar_haar (A : Cloud L) (S : Finset L) :
    (A.dualHaar S).IsAddHaarMeasure :=
  (exists_dual (A.haar S)).choose_spec.1

theorem dual_compatible (A : Cloud L) (S : Finset L) :
    DualPair (A.haar S) (A.dualHaar S) :=
  (exists_dual (A.haar S)).choose_spec.2

def primal (A : Cloud L) (S : Finset L) : ℝ :=
  (A.dualHaar S).real (A.evalCone S S)


private theorem tile_arith {j k t s u : ℝ} (h : j * k = 1) (ht : 0 < t) :
    t * (k * (s * u / t)) = u / j * s := by
  have hj : j ≠ 0 := left_ne_zero_of_mul_eq_one h
  rw [div_mul_eq_mul_div,eq_div_iff hj]
  calc
    _ = j * k * (s * u) := by field_simp
    _ = u * s := by rw [h,one_mul,mul_comm]

set_option maxHeartbeats 600000 in
theorem pyramid_value (h : A.MaxFace F S) (hr : r (A.axis S F) = 1)
    {x : L} (hx : x ∈ S) (hn : x ∉ F) :
    (A.rankV S : ℝ) * (A.dualHaar S).real (A.pyramid S x F) =
    (A.primal F / factor h hr (A.haar S) (A.haar F)) * A.slack F S x := by
  have hv : 0 < ((transpose (facetCoord h hr)).symm (A.ev S x)).1 := by
    rw [read_axis h hr hx]
    exact (A.sl h).2.2 x hx hn
  rw [tile_in_chart h hr,Chart.measure_pyramid_jac (A.dualHaar S) (A.dualHaar F)
      _ _ (A.evalCone_compact F F) hv,dimension,read_axis h hr hx,
      rank_facet h,Nat.cast_add,Nat.cast_one]
  exact tile_arith (DualPair.reciprocal (A.dual_compatible S) (A.dual_compatible F)
    (facetCoord h hr)) (show 0 < (A.rankV F : ℝ)+1 by positivity)

#print axioms pyramid_ae
#print axioms pyramid_value
end Winter.Cloud
