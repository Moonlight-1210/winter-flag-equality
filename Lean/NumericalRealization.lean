import NumericalStateFaces
import NumericalKadison
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
Realization on compact metrizable convex sets with a *fixed* extreme
boundary. No closedness condition is imposed on finite-dimensional
faces. The space whose numerical index occurs in the conclusion is
the space of all continuous affine functions on the compact state set.
-/
noncomputable section
open Set TopologicalSpace
namespace Winter.Numerical
set_option backward.isDefEq.respectTransparency false

namespace States
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] (D : X →ₗᵢ[ℝ] C(M,ℝ))
    (hi : Interpolates D) {e : X} (h1 : D e = 1)

def FiniteFace (F : Set (WeakDual ℝ X)) : Prop :=
  Convex ℝ F ∧ IsExtreme ℝ (K D) F ∧ FiniteDimensional ℝ (vectorSpan ℝ F)

include hi in
theorem hull_order {s t : Set M} :
    convexHull ℝ (point D '' s) ⊆ convexHull ℝ (point D '' t) ↔ s ⊆ t := by
  refine ⟨?_,fun h => convexHull_mono (image_mono h)⟩
  intro h p hp
  have hsub : convexHull ℝ (point D '' t) ⊆ K D :=
    convexHull_min (by rintro _ ⟨x,_,rfl⟩; exact point_mem D x) (convex D)
  have ht : point D p ∈ convexHull ℝ (point D '' t) :=
    h (subset_convexHull ℝ _ (mem_image_of_mem _ hp))
  have he : point D p ∈ (K D).extremePoints ℝ := by rw [extreme_eq D hi]; exact mem_range_self _
  obtain ⟨x,hx,hxp⟩ := extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset hsub ⟨ht,he⟩)
  rwa [← (independent D hi).injective hxp]

def faceOrder (h : Interpolates D) {u : X} (hu : D u = 1) :
    {s : Set M // s.Finite} ≃o {F : Set (WeakDual ℝ X) // FiniteFace D F} := by
  let φ (s : {s : Set M // s.Finite}) : {F : Set (WeakDual ℝ X) // FiniteFace D F} :=
    ⟨convexHull ℝ (point D '' s.val),(face_iff D h hu).mpr ⟨s,s.property,rfl⟩⟩
  have hle (s t) : φ s ≤ φ t ↔ s ≤ t := hull_order D h
  have hb : Function.Bijective φ := by
    constructor
    · intro s t he
      exact le_antisymm ((hle _ _).mp he.le) ((hle _ _).mp he.ge)
    intro F
    obtain ⟨s,hs,he⟩ := (face_iff D h hu).mp F.property
    exact ⟨⟨s,hs⟩,Subtype.ext he.symm⟩
  exact { toEquiv := Equiv.ofBijective φ hb
          map_rel_iff' := fun {s t} => hle s t }

/-- A complete list of geometric and numerical conclusions about K. -/
structure Realizes (r : ℝ) : Prop where
  compact : IsCompact (K D)
  convex : Convex ℝ (K D)
  metrizable : MetrizableSpace (K D)
  boundary : (K D).extremePoints ℝ = range (point D)
  topology : Nonempty (M ≃ₜ (K D).extremePoints ℝ)
  independence : AffineIndependent ℝ (point D)
  simplexFaces : ∀ s : Set M, s.Finite → IsExposed ℝ (K D) (convexHull ℝ (point D '' s))
  classification : ∀ F, FiniteFace D F ↔ ∃ s : Set M, s.Finite ∧ F = convexHull ℝ (point D '' s)
  order : Nonempty ({s : Set M // s.Finite} ≃o {F : Set (WeakDual ℝ X) // FiniteFace D F})
  extension : ∀ F, FiniteFace D F → ∀ f : WeakDual ℝ X → ℝ, AffineOnFace F f →
    (∀ p ∈ F, f p ∈ Icc (0:ℝ) 1) →
    ∃ l : StrongDual ℝ (WeakDual ℝ X), (∀ p ∈ K D, l p ∈ Icc (0:ℝ) 1) ∧ ∀ p ∈ F, l p = f p
  numerical : index (A D) = r

include hi h1 in
theorem realized [Nonempty M] [SeparableSpace X] [CompleteSpace X] [Nontrivial X] :
    Realizes D (index X) := by
  refine ⟨compact D,convex D,WeakDual.metrizable_of_isCompact ℝ X _ (compact D),
    extreme_eq D hi,⟨boundaryHomeomorph D hi⟩,affine_independent D hi,
    fun _ hs => finite_exposed D hi hs,fun _ => face_iff D hi h1,
    ⟨faceOrder D hi h1⟩,?_,numerical_index D h1⟩
  rintro F ⟨hf,he,hd⟩ f ha hr
  obtain ⟨x,hx,hx'⟩ := extend_effect D hi h1 hf he hd f ha hr
  exact ⟨weakEval x,hx,hx'⟩

theorem subspace_realized [Nonempty M] [T2Space M] [SecondCountableTopology M]
    {E : Submodule ℝ C(M,ℝ)} (hc : IsClosed (E : Set C(M,ℝ))) (he : (1:C(M,ℝ)) ∈ E)
    (h : FiniteInterpolation E) : Realizes E.subtypeₗᵢ (index E) := by
  have hh : CompleteSpace E := hc.isComplete.completeSpace_coe
  have hn : Nontrivial E := nontrivial_of_ne (⟨1,he⟩ : E) 0 (by
    intro h
    exact one_ne_zero (congrArg Subtype.val h))
  exact realized E.subtypeₗᵢ (of_finite h) (e := ⟨1,he⟩) rfl

end States

namespace Five

/-- One compact metrizable boundary and its finite-subset face order
realize every index in the indicated closed interval. -/
theorem realization {r : ℝ} (hl : 28/59 ≤ r) (hr : r ≤ 1) :
    ∃ E : Submodule ℝ C(Ω,ℝ), IsClosed (E : Set C(Ω,ℝ)) ∧ (1:C(Ω,ℝ)) ∈ E ∧
      FiniteInterpolation E ∧ States.Realizes E.subtypeₗᵢ r := by
  obtain ⟨E,hc,he,hi,h⟩ := common_boundary hl hr
  exact ⟨E,hc,he,hi,h ▸ States.subspace_realized hc he hi⟩

#print axioms States.faceOrder
#print axioms States.realized
#print axioms realization
end Five
end Winter.Numerical
