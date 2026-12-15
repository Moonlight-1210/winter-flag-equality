import NumericalFamilyRealization

/-!
Every value in the interval is the common index of a full affine space.
It is attained there by a rank-one endomorphism whose square vanishes.
The affine extension and retraction criteria hold on the same nested family.
-/
noncomputable section
namespace Winter.Numerical.Five.Square
open States
set_option backward.isDefEq.respectTransparency false

theorem affine_square {s : ℝ} (hs : Valid s) :
    Family.Profile (obs s) (k s) (k s) ∧
    AttainedSquare (A (Family.embed (obs s))) (k s) := by
  obtain ⟨hi,hr,hw⟩ := exact_indices hs
  exact ⟨Family.realization (Family.square_good s) hi hr,
    Family.attained_square (Family.square_good s) hw⟩

theorem affine_square_range {r : ℝ} (hl : 100000/205701 ≤ r) (hu : r ≤ 50000/50001) :
    Family.Profile (obs (param r)) r r ∧
    AttainedSquare (A (Family.embed (obs (param r)))) r := by
  obtain ⟨h,he⟩ := inverse hl hu
  simpa only [he] using affine_square h

#print axioms affine_square_range
end Winter.Numerical.Five.Square
