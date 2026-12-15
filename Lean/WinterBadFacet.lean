import WinterMinimalHigh

/-! Localize a first failure at a specified bad facet, using only
the Hanner property on proper faces. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter
open Cloud

theorem Cloud.TwoLevel.blocked_iff_not_one {L : Type*} {A : Cloud L} {F : Finset L}
    (ht : A.TwoLevel A.P) (hf : A.MaxFace F A.P)
    (hc : ∀ {G T}, A.Ex T F → A.MaxFace G T →
      ∀ u ∈ A.V, ∀ i ∈ T, ∀ j ∈ T, ∃ k ∈ G, u k ≤ u i ∨ u j ≤ u k) :
    A.Blocked A.P F ↔ ¬ A.LiftBound A.P F 1 := by
  refine ⟨fun hb => hb.not_one ht (Finset.Subset.refl _),?_⟩
  intro hl
  by_contra hnb
  apply hl
  apply CanLift.bound _ hf
  apply canLift_of_binary hf .root hc
  intro u hu hb
  obtain ⟨y,hy,hmin⟩ := (A.P \ F).exists_min_image u (Finset.sdiff_nonempty.mpr hf.2.1.2)
  obtain ⟨hy',hyf⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨g,hg,h0,h1⟩ := ht hf
  let v := u - u y • g
  have he (z) (hz : z ∈ F) : v z = u z := by simp [v,h0 z hz]
  refine ⟨v,A.V.sub_mem hu (A.V.smul_mem _ hg),?_,he⟩
  intro z hz
  by_cases hz' : z ∈ F
  · rw [he _ hz']
    rcases hb _ hz' with e|e <;> simp [e]
  have hq := (reached_iff_ex (hf.1.2.1.mono hf.1.1)).mp (Cloud.Reached.root (A := A))
  rw [show v z = u z - u y by simp [v,h1 z hz hz']]
  refine ⟨sub_nonneg.mpr (hmin _ (Finset.mem_sdiff.mpr ⟨hz,hz'⟩)),?_⟩
  by_contra! hd
  obtain ⟨r,hr,_,hs⟩ := ht.extract hq hf hz hz' hy' hyf u hu hb (by linarith)
  obtain ⟨s,hs',hpair⟩ := hs hd
  refine hnb ⟨hf,z,Finset.mem_sdiff.mpr ⟨hz,hz'⟩,y,hy,r,s,hr,hs',
    fun i hi => (hpair i hi).trans ?_⟩
  rcases hb _ hi with e|e <;> simp [e]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P F : Finset E}

theorem firstLoss_of_bad_facet (ht : (polytope P).TwoLevel (vertices P))
    (hp : ∀ T, (polytope P).Ex T (vertices P) → T ⊂ vertices P →
      HannerFace (convexHull ℝ (T : Set E)))
    (hf : (polytope P).MaxFace F (vertices P))
    (hl : ¬ (polytope P).LiftBound (vertices P) F 1) :
    (polytope P).FirstLoss (vertices P) F := by
  have he : (polytope P).Ex (vertices P) (vertices P) :=
    (reached_iff_ex (hf.1.2.1.mono hf.1.1)).mp .root
  refine ⟨he,?_,?_⟩
  · have ht' : (polytope P).TwoLevel (polytope P).P := ht
    apply (ht'.blocked_iff_not_one hf _).mpr hl
    intro G T hT hG
    have hc : (polytope F).model.Cover :=
      (cover_iff_extendsEffects F).mpr (hp F hf.1 hf.2.1).extendsEffects
    have hr : (polytope F).Reached F := by
      have hv : (polytope F).Reached (vertices F) := .root
      rwa [true_subset (P := P) hf.1.1] at hv
    exact cover_of_lift hG ((Cloud.cover_iff _).mp hc (reached_of_ex hr hT) hG)
  intro G T hG hs hb
  exact hb.not_one (ht.face hG) hG.1 ((hp _ hG hs).unit_cost hG.1 hb.1)

#print axioms Cloud.TwoLevel.blocked_iff_not_one
#print axioms firstLoss_of_bad_facet
end Winter
