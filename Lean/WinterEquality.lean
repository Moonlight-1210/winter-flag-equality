import WinterMeasure
import WinterFaces

/-! The calibration is supplied by actual volumes on the affine value
space and its dual. No facet balance is an assumption in the final results. -/
noncomputable section
open scoped Classical
open MeasureTheory Set Winter.DualSpace
namespace Winter
namespace Cloud
variable {L : Type*} (A : Cloud L)

theorem primal_balance : A.PyramidBalance A.primal := by
  intro S hr hs R hR x hx
  let T := (A.facets S).filter (fun F => x ∉ F)
  let μ := A.dualHaar S
  have hcomp (F) (hf : F ∈ T) : IsCompact (A.pyramid S x F) :=
    compact_pyramid (mem_facets.mp (Finset.mem_filter.mp hf).1) x
  have hd : (T : Set (Finset L)).Pairwise
      (fun F G => AEDisjoint μ (A.pyramid S x F) (A.pyramid S x G)) := by
    intro F hf G hg hfg
    obtain ⟨hf,hxF⟩ := Finset.mem_filter.mp hf
    obtain ⟨hg,hxG⟩ := Finset.mem_filter.mp hg
    exact pyramid_ae μ (mem_facets.mp hf) (mem_facets.mp hg) hfg hx hxF hxG
  have he : A.primal S = ∑ F ∈ T, μ.real (A.pyramid S x F) := by
    unfold primal
    rw [measureReal_def,pyramid_union hr hs hx,
      measure_biUnion_finset₀ hd (fun F hf => (hcomp F hf).measurableSet.nullMeasurableSet),
      ENNReal.toReal_sum (fun F hf => (hcomp F hf).measure_ne_top)]
    rfl
  rw [he,Finset.mul_sum]
  let f := fun F => A.primal F / A.jacAt S R hR F * A.slack F S x
  have hsum : ∑ F ∈ T, f F = ∑ F ∈ A.facets S, f F := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro F hf ht
    have hxf : x ∈ F := by_contra fun hn => ht (Finset.mem_filter.mpr ⟨hf,hn⟩)
    unfold f
    rw [(A.sl (mem_facets.mp hf)).2.1 x hxf,mul_zero]
  refine hsum.symm.trans (Finset.sum_congr rfl ?_)
  intro F hf
  obtain ⟨hf,hn⟩ := Finset.mem_filter.mp hf
  unfold f jacAt
  rw [dif_pos hf]
  exact (pyramid_value (mem_facets.mp hf) (hR F hf) hx hn).symm

theorem primal_point {S : Finset L} (hs : S.card = 1) :
    0 < A.primal S ∧ A.mass A.primal S = 1 := by
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hs
  subst S
  have he := DualPair.segment_value (A.dual_compatible {x}) (A.rank_point hs)
    (e := A.unitVec {x}) (p := A.ev {x} x) (A.at_unit (Finset.mem_singleton_self x))
  rw [← segment_point A hs,← cone_point A {x}] at he
  constructor
  · exact pos_of_mul_pos_right (he.symm ▸ zero_lt_one : 0 <
      (A.haar {x}).real (Shadow.body {x} (A.valAt {x})) * A.primal {x}) measureReal_nonneg
  rw [mass,A.rank_point hs,Nat.factorial_one,Nat.cast_one,one_pow,one_mul,mul_comm]
  exact he

theorem actual (hn : A.P.Nonempty) : A.Calibrated (A.mass A.primal) :=
  calibrate hn A.primal_balance (fun _ _ hs => A.primal_point hs)

theorem mass_bound (hn : A.P.Nonempty) : A.mass A.primal A.P ≤ A.flags A.P :=
  (A.actual hn).bound .root

theorem mass_eq_iff (hn : A.P.Nonempty) :
    A.mass A.primal A.P = A.flags A.P ↔ A.model.Cover :=
  (A.actual hn).equality_iff

#print axioms primal_balance
#print axioms actual
#print axioms mass_eq_iff
end Cloud

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Finset E}

theorem vertices_nonempty (hs : S.Nonempty) : (vertices S).Nonempty := by
  rw [← Finset.coe_nonempty,← convexHull_nonempty_iff (𝕜 := ℝ),vertices_hull]
  exact convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hs)

theorem hull_mass_eq_iff [FiniteDimensional ℝ E] (hs : S.Nonempty) :
    (polytope S).mass (polytope S).primal (vertices S) =
      (polytope S).flags (vertices S) ↔ ExtendsEffects (convexHull ℝ (S : Set E)) :=
  ((polytope S).mass_eq_iff (vertices_nonempty hs)).trans (cover_iff_extendsEffects S)

#print axioms hull_mass_eq_iff
end Winter
