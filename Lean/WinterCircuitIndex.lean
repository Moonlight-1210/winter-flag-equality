import WinterCircuit
import WinterStarIndex
import WinterStarExtension
import WinterStarRetract

/-! Full-dimensional examples with numerical index one and exact, arbitrarily
large extension cost. The examples have only two more vertices than their
ambient dimension. -/
noncomputable section
open scoped Classical
open Set Module
namespace Winter.Circuit
variable {I : Type*} [Fintype I] [Nonempty I]

/-- Any proper face omits at least one entry on each side of the relation.
Thus arbitrary values on the face can be balanced away from it. -/
theorem proper_simplex {G : Finset (Space I)}
    (he : (polytope (points I)).Ex G (vertices (points I))) (hp : G ⊂ vertices (points I)) :
    G.card = (polytope (points I)).rankV G := by
  rw [vertices_eq] at he hp
  obtain ⟨⟨i,hi⟩,_⟩ := missing he hp
  have ht : (polytope (points I)).Space G = ⊤ := by
    refine eq_top_iff.mpr ?_
    intro u _
    let f (z : Space I) := if h : z ∈ G then u ⟨z,h⟩ else 0
    let c := (∑ j, f (q j)) - ∑ j, f (p j)
    let a (j : Option I) := f (p j) + if j = i then c else 0
    let b (j : Option I) := f (q j)
    have e : ∑ j, a j = ∑ j, b j := by
      simp [a,b,Finset.sum_add_distrib,c]
    obtain ⟨w,hw,ew,ew'⟩ := prescribe a b e
    have h (z) (hz : z ∈ G) : w z = f z := by
      rcases mem.mp (he.1 hz) with ⟨j,rfl⟩|⟨j,rfl⟩
      · have ne : j ≠ i := by rintro rfl; exact hi hz
        simp [ew,a,ne]
      exact ew' j
    refine ⟨⟨w,hw⟩,funext fun z => ?_⟩
    change w z = u z
    rw [h _ z.property]
    exact dif_pos z.property
  rw [Cloud.rankV,ht,finrank_top,finrank_pi,Fintype.card_coe]

theorem simplex_star : (polytope (points I)).SimplexStar (vertices (points I)) (base I) :=
  ⟨facet,proper_simplex facet.1 facet.2.1,fun _ _ _ hg _ => proper_simplex hg.1 hg.2.1⟩

theorem index_one : Numerical.index (AffineBallSpace (points I)) = 1 :=
  simplex_star.index twoLevel

theorem linear_exact (a : ℝ) :
    (polytope (points I)).LinearLiftBound (vertices (points I)) (base I) a ↔
      (Fintype.card I : ℝ) ≤ a := by
  obtain ⟨D⟩ := simplex_star.data (twoLevel (I := I))
  obtain ⟨h,h'⟩ := D.all_costs facet.1 facet.2.1 a
  exact h'.trans (h.symm.trans (exact_bound a))

theorem full_separation (a : ℝ) :
    affineSpan ℝ (points I : Set (Space I)) = ⊤ ∧
    (vertices (points I)).card = finrank ℝ (Space I) + 2 ∧
    (polytope (points I)).TwoLevel (vertices (points I)) ∧
    (polytope (points I)).SimplexStar (vertices (points I)) (base I) ∧
    Numerical.index (AffineBallSpace (points I)) = 1 ∧
    ((polytope (points I)).LiftBound (vertices (points I)) (base I) a ↔
      (Fintype.card I : ℝ) ≤ a) ∧
    ((polytope (points I)).LinearLiftBound (vertices (points I)) (base I) a ↔
      (Fintype.card I : ℝ) ≤ a) := by
  refine ⟨spanning,?_,twoLevel,simplex_star,index_one,exact_bound a,linear_exact a⟩
  rw [size,finrank_prod,finrank_pi,two_mul]

theorem unbounded (a : ℝ) :
    ∃ k : ℕ, 0 < k ∧ Numerical.index (AffineBallSpace (points (Fin k))) = 1 ∧
      ¬ (polytope (points (Fin k))).LiftBound
        (vertices (points (Fin k))) (base (Fin k)) a := by
  obtain ⟨n,hn⟩ := exists_nat_gt a
  refine ⟨n+1,Nat.succ_pos _,index_one,?_⟩
  rw [exact_bound,Fintype.card_fin,Nat.cast_succ]
  linarith

#print axioms full_separation
#print axioms unbounded
end Winter.Circuit
