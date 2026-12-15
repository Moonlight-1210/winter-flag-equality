import WinterCloud

/-! A common condition for the central facet and mixed facet arguments. -/
open scoped Classical
namespace Winter.Cloud
variable {L : Type*}

/-- Every bottom vertex has a top partner with the same values on all
binary affine functions that vary on the top. -/
def Matches (A : Cloud L) (F S : Finset L) : Prop :=
  ∀ x ∈ F, ∃ a ∈ S \ F, ∀ u ∈ A.V,
    (∀ z ∈ S, u z = 0 ∨ u z = 1) →
    (∃ i ∈ S \ F, ∃ j ∈ S \ F, u i ≠ u j) → u x = u a

end Winter.Cloud
