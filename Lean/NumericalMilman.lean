import NumericalBall
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Exposed

/-!
Milman's converse, proved by a finite cover of the compact generating
set by slices of the compact convex set. No barycenter theorem is used.
-/
noncomputable section
open Set
namespace Winter.Numerical
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

theorem compact_join {S T : Set V} (hS : IsCompact S) (hT : IsCompact T) :
    IsCompact (convexJoin ℝ S T) := by
  let f (p : ℝ × V × V) := p.1 • p.2.1 + (1-p.1) • p.2.2
  have he : convexJoin ℝ S T = f '' (Icc 0 1 ×ˢ S ×ˢ T) := by
    ext x
    rw [mem_convexJoin]
    constructor
    · rintro ⟨y,hy,z,hz,a,b,ha,hb,hab,rfl⟩
      refine ⟨(a,y,z),⟨⟨ha,by linarith⟩,hy,hz⟩,?_⟩
      change a • y + (1-a) • z = a • y + b • z
      rw [show 1-a=b by linarith]
    rintro ⟨⟨a,y,z⟩,⟨⟨ha,ha'⟩,hy,hz⟩,rfl⟩
    exact ⟨y,hy,z,hz,a,1-a,ha,sub_nonneg.mpr ha',by ring,rfl⟩
  rw [he]
  exact (isCompact_Icc.prod (hS.prod hT)).image (by unfold f; fun_prop)

theorem finite_union_hull {I : Type*} (A : I → Set V)
    (hc : ∀ i, IsCompact (A i)) (hv : ∀ i, Convex ℝ (A i)) (F : Finset I) :
    IsCompact (convexHull ℝ (⋃ i ∈ F, A i)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F _ ih =>
    rw [Finset.set_biUnion_insert]
    rcases (A i).eq_empty_or_nonempty with h|h
    · rwa [h,empty_union]
    rcases (⋃ j ∈ F, A j).eq_empty_or_nonempty with k|k
    · rw [k,union_empty,(hv _).convexHull_eq]
      exact hc i
    rw [convexHull_union h k,(hv _).convexHull_eq]
    exact compact_join (hc i) ih

variable [T2Space V] [LocallyConvexSpace ℝ V]

theorem milman {C : Set V} (hc : IsCompact C) (hk : IsCompact (closure (convexHull ℝ C))) :
    (closure (convexHull ℝ C)).extremePoints ℝ ⊆ C := by
  classical
  intro x hx
  by_contra he
  let K := closure (convexHull ℝ C)
  have hv : Convex ℝ K := (convex_convexHull ℝ _).closure
  have hsub : C ⊆ K := (subset_convexHull ℝ _).trans subset_closure
  have hs (y : C) : ∃ (f : StrongDual ℝ V) (a : ℝ), f x < a ∧ a < f y := by
    obtain ⟨f,hf⟩ := geometric_hahn_banach_point_point
      (show x ≠ y.val from fun e => he (e.symm ▸ y.property))
    exact ⟨f,exists_between hf⟩
  choose f a hl hr using hs
  let O (y : C) := {z : V | a y < f y z}
  let P (y : C) := K ∩ {z : V | a y ≤ f y z}
  have ho (y : C) : IsOpen (O y) := isOpen_lt continuous_const (f y).continuous
  have hcp (y : C) : IsCompact (P y) :=
    hk.inter_right (isClosed_le continuous_const (f y).continuous)
  have hvp (y : C) : Convex ℝ (P y) :=
    hv.inter ((convex_Ici _).linear_preimage (f y).toLinearMap)
  obtain ⟨F,hF⟩ := hc.elim_finite_subcover O ho
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hr _⟩)
  let B := ⋃ i ∈ F, P i
  have hB : C ⊆ B := by
    intro y hy
    obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (hF hy)
    exact mem_iUnion₂.mpr ⟨i,hi,hsub hy,show a i ≤ f i y from (show a i < f i y from hiy).le⟩
  have hk' : K = convexHull ℝ B := by
    apply Subset.antisymm
    · exact closure_minimal (convexHull_mono hB) (finite_union_hull P hcp hvp F).isClosed
    apply convexHull_min _ hv
    exact iUnion₂_subset (fun _ _ => inter_subset_left)
  change x ∈ K.extremePoints ℝ at hx
  rw [hk'] at hx
  obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp (extremePoints_convexHull_subset hx)
  exact (hl i).not_ge hi.2

#print axioms milman
end Winter.Numerical
