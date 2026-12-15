import WinterCenterBound

/-! A free sum in terms of affine values. The two blocks have complementary
directions about the same relative interior point. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*}

structure Glued (A : Cloud L) (S B D : Finset L) (c : StrongDual ℝ (A.Space S)) : Prop where
  left : B.Nonempty
  right : D.Nonempty
  disjoint : Disjoint B D
  union : B ∪ D = S
  one : c (A.unitVec S) = 1
  glue : ∀ u (hu : u ∈ A.V) v (hv : v ∈ A.V), c (A.rep S u hu) = c (A.rep S v hv) →
    ∃ w ∈ A.V, (∀ i ∈ B, w i = u i) ∧ ∀ i ∈ D, w i = v i
  positive_left : ∀ w (hw : w ∈ A.V), (∀ i ∈ B, 0 ≤ w i) → (∃ i ∈ B, 0 < w i) →
    0 < c (A.rep S w hw)
  positive_right : ∀ w (hw : w ∈ A.V), (∀ i ∈ D, 0 ≤ w i) → (∃ i ∈ D, 0 < w i) →
    0 < c (A.rep S w hw)

end Winter.Cloud
