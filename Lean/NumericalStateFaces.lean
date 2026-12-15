import NumericalStates
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-!
All finite-dimensional faces, including faces not assumed closed.
A face lies in the hyperplane of normalized states. Its intersection
description using the linear span follows by combining positive and
negative parts. On such a face, every affine effect extends by an
actual evaluation functional with values in the same interval.
-/
noncomputable section
open Set
namespace Winter.Numerical
set_option backward.isDefEq.respectTransparency false

namespace States

section Span
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {F P : Set V}

private theorem combine (hf : Convex ℝ F) {x y : V} (hx : x ∈ F) (hy : y ∈ F)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ z ∈ F, (a+b) • z = a • x + b • y := by
  have h : 0 < a+b := by positivity
  refine ⟨_,hf hx hy (div_nonneg ha.le h.le) (div_nonneg hb.le h.le) ?_,?_⟩
  · rw [← add_div,div_self h.ne']
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne']

theorem span_difference (hf : Convex ℝ F) (hne : F.Nonempty) {z : V}
    (hz : z ∈ Submodule.span ℝ F) :
    ∃ x ∈ F, ∃ y ∈ F, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ z = a • x - b • y := by
  obtain ⟨w,hw⟩ := hne
  induction hz using Submodule.span_induction with
  | mem z h => exact ⟨z,h,z,h,2,1,by norm_num,by norm_num,by module⟩
  | zero => exact ⟨w,hw,w,hw,1,1,by norm_num,by norm_num,by module⟩
  | add x y _ _ h k =>
    obtain ⟨u,hu,v,hv,a,b,ha,hb,rfl⟩ := h
    obtain ⟨p,hp,q,hq,c,d,hc,hd,rfl⟩ := k
    obtain ⟨r,hr,he⟩ := combine hf hu hp ha hc
    obtain ⟨s,hs,he'⟩ := combine hf hv hq hb hd
    exact ⟨r,hr,s,hs,a+c,b+d,by positivity,by positivity,by rw [he,he']; abel⟩
  | smul c x _ h =>
    obtain ⟨u,hu,v,hv,a,b,ha,hb,rfl⟩ := h
    rcases lt_trichotomy 0 c with he|rfl|he
    · exact ⟨u,hu,v,hv,c*a,c*b,by positivity,by positivity,by module⟩
    · exact ⟨w,hw,w,hw,1,1,by norm_num,by norm_num,by module⟩
    exact ⟨v,hv,u,hu,-c*b,-c*a,mul_pos (neg_pos.mpr he) hb,
      mul_pos (neg_pos.mpr he) ha,by module⟩

theorem face_equation (hf : Convex ℝ F) (hex : IsExtreme ℝ P F)
    (l : V →ₗ[ℝ] ℝ) (hl : ∀ x ∈ P, l x = 1) :
    F = P ∩ (Submodule.span ℝ F : Set V) := by
  refine Subset.antisymm (fun z hz => ⟨hex.subset hz,Submodule.subset_span hz⟩) ?_
  rintro z ⟨hz,hz'⟩
  have h₀ := hl z hz
  rcases F.eq_empty_or_nonempty with he|hne
  · have h : z = 0 := by simpa [he] using hz'
    rw [h,map_zero] at h₀
    exact (zero_ne_one h₀).elim
  obtain ⟨x,hx,y,hy,a,b,ha,hb,he⟩ := span_difference hf hne hz'
  have hh := congrArg l he
  rw [map_sub,map_smul,map_smul,h₀,hl _ (hex.subset hx),hl _ (hex.subset hy),
    smul_eq_mul,smul_eq_mul] at hh
  apply hex.left_mem_of_mem_openSegment hz (hex.subset hy) hx
  refine ⟨1/a,b/a,by positivity,by positivity,?_,?_⟩
  · rw [← add_div,div_eq_one_iff_eq ha.ne']
    linarith
  rw [he,smul_sub,smul_smul,smul_smul,one_div,inv_mul_cancel₀ ha.ne',one_smul,← div_eq_inv_mul]
  abel

theorem span_finite (hd : FiniteDimensional ℝ (vectorSpan ℝ F)) :
    FiniteDimensional ℝ (Submodule.span ℝ F) := by
  apply Submodule.finiteDimensional_of_le (S₂ := vectorSpan ℝ (insert 0 F))
  rw [Submodule.span_le]
  intro x hx
  have h := vsub_mem_vectorSpan ℝ (mem_insert_of_mem (0:V) hx) (mem_insert _ _)
  simpa using h

end Span

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] (D : X →ₗᵢ[ℝ] C(M,ℝ))
    (hi : Interpolates D) {e : X} (h1 : D e = 1)
    {F : Set (WeakDual ℝ X)}

include h1 in
theorem finite_face_compact (hf : Convex ℝ F) (hex : IsExtreme ℝ (K D) F)
    (hd : FiniteDimensional ℝ (vectorSpan ℝ F)) : IsCompact F := by
  have hm := span_finite hd
  have he := face_equation hf hex (weakEval e).toLinearMap (fun _ hp => normalized D h1 hp)
  rw [he]
  exact (compact D).inter_right (Submodule.closed_of_finiteDimensional _)

include hi in
theorem finite_preimage (hd : FiniteDimensional ℝ (vectorSpan ℝ F)) :
    (point D ⁻¹' F).Finite := by
  have hm := span_finite hd
  let s := point D ⁻¹' F
  let V := Submodule.span ℝ F
  let p : s → V := fun x => ⟨point D x,Submodule.subset_span x.property⟩
  have h : LinearIndependent ℝ p := LinearIndependent.of_comp V.subtype
    ((independent D hi).comp (fun x : s => (x:M)) Subtype.val_injective)
  exact finite_coe_iff.mp h.finite

include hi h1 in
theorem face_hull (hf : Convex ℝ F) (hex : IsExtreme ℝ (K D) F)
    (hd : FiniteDimensional ℝ (vectorSpan ℝ F)) :
    F = convexHull ℝ (point D '' (point D ⁻¹' F)) := by
  have hs := finite_preimage D hi hd
  have he : F.extremePoints ℝ ⊆ point D '' (point D ⁻¹' F) := by
    rw [image_preimage_eq_inter_range]
    exact subset_inter extremePoints_subset (hex.extremePoints_subset_extremePoints.trans
      (extreme_subset D))
  refine Subset.antisymm ?_ (convexHull_min (image_preimage_subset _ _) hf)
  calc
    F = closure (convexHull ℝ (F.extremePoints ℝ)) :=
      (closure_convexHull_extremePoints (finite_face_compact D h1 hf hex hd) hf).symm
    _ ⊆ convexHull ℝ (point D '' (point D ⁻¹' F)) :=
      closure_minimal (convexHull_mono he) ((hs.image _).isClosed_convexHull ℝ)

include hi h1 in
theorem face_iff :
    (Convex ℝ F ∧ IsExtreme ℝ (K D) F ∧ FiniteDimensional ℝ (vectorSpan ℝ F)) ↔
    ∃ s : Set M, s.Finite ∧ F = convexHull ℝ (point D '' s) := by
  constructor
  · rintro ⟨hf,hex,hd⟩
    exact ⟨_,finite_preimage D hi hd,face_hull D hi h1 hf hex hd⟩
  rintro ⟨s,hs,rfl⟩
  refine ⟨convex_convexHull _ _,(finite_exposed D hi hs).isExtreme,?_⟩
  rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan]
  exact finiteDimensional_vectorSpan_of_finite ℝ (hs.image _)
def AffineOnFace {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Set V) (f : V → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    f (a • x + b • y) = a*f x + b*f y

include hi h1 in
theorem extend_effect (hf : Convex ℝ F) (hex : IsExtreme ℝ (K D) F)
    (hd : FiniteDimensional ℝ (vectorSpan ℝ F)) (f : WeakDual ℝ X → ℝ)
    (ha : AffineOnFace F f) (hr : ∀ p ∈ F, f p ∈ Icc (0:ℝ) 1) :
    ∃ v : X, (∀ p ∈ K D, p v ∈ Icc (0:ℝ) 1) ∧ ∀ p ∈ F, p v = f p := by
  let s := point D ⁻¹' F
  let g (x : s) := 2 * f (point D x) - 1
  have hg (x : s) : |g x| ≤ 1 := by
    obtain ⟨h,h'⟩ := hr (point D x) x.property
    unfold g
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨u,hn,hu,_⟩ := hi s (finite_preimage D hi hd) g hg
  let v := (1/2:ℝ) • (u+e)
  have hv (x : M) : D v x = (D u x + 1)/2 := by
    unfold v
    rw [map_smul,map_add,h1,ContinuousMap.smul_apply,ContinuousMap.add_apply,
      ContinuousMap.one_apply,smul_eq_mul]
    ring
  refine ⟨v,fun p hp => between D hp (fun x => ?_),?_⟩
  · have h : |D u x| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact ((D u).norm_coe_le_norm _).trans ((D.norm_map _).le.trans hn)
    rw [hv]
    rw [abs_le] at h
    constructor <;> linarith
  let S := {p ∈ F | weakEval v p = f p}
  have hs : point D '' s ⊆ S := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨hx,?_⟩
    have hu' : D u x = 2 * f (point D x) - 1 := hu ⟨x,hx⟩
    rw [eval_point,hv,hu']
    ring
  have hc : Convex ℝ S := by
    intro p hp q hq a b ha' hb hab
    refine ⟨hf hp.1 hq.1 ha' hb hab,?_⟩
    rw [ha p hp.1 q hq.1 a b ha' hb hab,map_add,map_smul,map_smul,hp.2,hq.2,
      smul_eq_mul,smul_eq_mul]
  have h : F ⊆ S := (face_hull D hi h1 hf hex hd).subset.trans (convexHull_min hs hc)
  exact fun _ hp => (h hp).2

#print axioms face_equation
#print axioms finite_face_compact
#print axioms face_iff
#print axioms extend_effect
end States
end Winter.Numerical
