import WinterClusterParts

/-! Necessity of the free sum with special simplex barycenters. -/
noncomputable section
open scoped Classical
open Set
namespace Winter
open Cloud
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P S F : Finset E} {k : ℕ}

/-- A partition of the actual vertices into Hanner faces, each complementary
to all the other parts combined at the same point. On each part this point
is the barycenter of a special simplex with k + 1 vertices. -/
def SpecialSum (P S : Finset E) (k : ℕ) : Prop :=
  S.Nonempty ∧ ∃ (c : StrongDual ℝ ((polytope P).Space S)) (parts : Finset (Finset E)),
    (∀ i ∈ S, ∃! B, B ∈ parts ∧ i ∈ B) ∧
    ∀ B ∈ parts, ∃ hg : (polytope P).Glued S B (S \ B) c,
      HannerFace (convexHull ℝ (B : Set E)) ∧
      ∃ T, (polytope P).SpecialSimplex B T ∧ T.card = k+1 ∧
        (T.card : ℝ) • hg.leftCenter = ∑ i ∈ T, (polytope P).ev B i

theorem Cloud.FirstLoss.special_sum (h : (polytope P).FirstLoss S F)
    (ht : (polytope P).TwoLevel (vertices P)) (hk : 3 ≤ k)
    (hc : ∀ a : ℝ, (polytope P).LiftBound S F a ↔ (k:ℝ) ≤ a) :
    SpecialSum P S k := by
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hl : ¬ (polytope P).LiftBound S F 2 := fun e => by linarith [(hc _).mp e]
  have hf := h.pair.1
  have hr := reached_of_ex .root h.face
  have hs := ht.face h.face
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hf.2.1.2
  obtain ⟨c,hg⟩ := (h.ridge_cut ht hl hx).glued hs hr hf
  obtain ⟨r,_,hrc⟩ := hg.common_center hs hr
  refine ⟨h.face.2.1,c,(polytope P).Parts S F,h.partition ht hl,?_⟩
  intro U hU
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨B,d,hd,he,hh,T,hT,eq,htc⟩ := h.cluster_block ht hl hy
  obtain ⟨_,rfl⟩ := hrc.unique htc hs hr hg.size
  have hsize : (T.card:ℝ)-1 = k := by
    have ec := (h.center_cost ht htc).2
    exact le_antisymm ((ec _).1.mp ((hc _).mpr le_rfl)) ((hc _).mp ((ec _).1.mpr le_rfl))
  have e : T.card = k+1 := by
    have e' : (T.card:ℝ) = k+1 := by linarith
    exact_mod_cast e'
  rw [← he,hd.recover hs hr hf]
  exact ⟨hd,hh,T,hT,e,eq⟩

#print axioms Cloud.FirstLoss.special_sum
end Winter
