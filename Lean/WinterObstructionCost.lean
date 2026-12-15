import WinterIntegerCost

/-! Every nonsharp two-level finite hull has a cover whose two optimal
extension costs agree and are attained at the same integer. -/
noncomputable section
open scoped Classical
open AffineExtension Set
namespace Winter
open Cloud
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P S F : Finset E}

theorem Cloud.FirstLoss.integer_cost (h : (polytope P).FirstLoss S F)
    (ht : (polytope P).TwoLevel (vertices P)) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ ((polytope P).rankV S - 1) / 2 ∧
      ∀ a : ℝ, ((polytope P).LiftBound S F a ↔ (k : ℝ) ≤ a) ∧
        ((polytope P).SectionBound S F a ↔ (k : ℝ) ≤ a) := by
  let A := polytope P
  have hT : A.TwoLevel S := ht.face h.face
  obtain ⟨hf,x,hx,y,hy,p,q,hp,hq,he⟩ := h.pair
  have hs : F ⊆ vertices P := hf.1.1.trans h.face.1
  have hu : p+q ∈ A.V := A.V.add_mem hp.1.1 hq.1.1
  have hb (i) (hi : i ∈ F) : (p+q) i = 0 ∨ (p+q) i = 1 := by
    simp only [Pi.add_apply]
    rcases hp.1.binary i (hs hi) with e|e <;> rcases hq.1.binary i (hs hi) with f|f <;>
      (first | left; linarith [he i hi] | right; linarith [he i hi])
  have hd : (p+q) x - (p+q) y = 2 := by norm_num [hp.2,hq.2]
  let k := ⌊‖A.probe F x - A.probe F y‖ / 2⌋₊
  have hk : (2:ℝ) ≤ k := hd ▸ hT.delta_binary_bound hf hx hy hu hb
  have hc (u) (hu : u ∈ A.V) (he : Effect F u) :
      u ∈ convexHull ℝ {v | v ∈ A.V ∧ ∀ z ∈ F, v z = 0 ∨ v z = 1} := by
    have hh := h.proper_hanner ht hf.1 hf.2.1
    have e := true_subset (P := P) hs
    have he' : Effect (vertices F) u := by rwa [e]
    have hm := hh.effect_mem_convexHull_binary hu he'
    rwa [e] at hm
  have hn : ‖A.probe F x - A.probe F y‖ = 2 * (k : ℝ) := hT.delta_norm hf hx hy hc
  have ha (a : ℝ) : (A.LiftBound S F a ↔ (k : ℝ) ≤ a) ∧
      (A.SectionBound S F a ↔ (k : ℝ) ≤ a) := by
    obtain ⟨hl,hr⟩ := h.pair_cost ht hx hy hu hb (by linarith) a
    have e : 1 ≤ a ∧ ‖A.probe F x - A.probe F y‖ ≤ 2*a ↔ (k : ℝ) ≤ a := by
      rw [hn]
      constructor
      · intro ht
        linarith [ht.2]
      intro h'
      constructor <;> linarith
    exact ⟨hl.trans e,hr.trans e⟩
  refine ⟨k,by exact_mod_cast hk,?_,ha⟩
  have hl : A.LiftBound S F (max 1 (↑((A.rankV S - 1) / 2) : ℝ)) :=
    fun _ hu => hT.extension_bound (reached_of_ex .root h.face) hf.1 hu
  have hm := (le_max_iff.mp ((ha _).1.mp hl)).resolve_left (by linarith)
  exact_mod_cast hm

theorem exists_integer_obstruction (hn : P.Nonempty)
    (ht : (polytope P).TwoLevel (vertices P)) (hh : ¬ HannerFace (convexHull ℝ (P : Set E))) :
    ∃ S F, (polytope P).FirstLoss S F ∧ JoinShape (convexHull ℝ (F : Set E)) ∧
      ∃ k : ℕ, 2 ≤ k ∧ k ≤ ((polytope P).rankV S - 1) / 2 ∧
        ∀ a : ℝ, ((polytope P).LiftBound S F a ↔ (k : ℝ) ≤ a) ∧
          ((polytope P).SectionBound S F a ↔ (k : ℝ) ≤ a) := by
  have hb : (polytope P).Forbidden := by
    by_contra he
    exact hh ((hannerFace_iff_rows hn).mpr ⟨ht,he⟩)
  obtain ⟨S,F,h⟩ := hb.first
  exact ⟨S,F,h,h.join ht,h.integer_cost ht⟩

#print axioms Cloud.FirstLoss.integer_cost
#print axioms exists_integer_obstruction
end Winter
