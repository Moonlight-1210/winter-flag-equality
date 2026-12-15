import WinterSharpBlocks
import WinterStarIndex

/-! Pin-preserving selection below an arbitrary strict threshold. -/
noncomputable section
open scoped Classical
open Set AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S T : Finset L} {u v : Func L}

private theorem pin_at_left (hf : Effect S u) (hg : Effect S v)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hs : a+b = 1) {i}
    (hi : Pin S (a • u + b • v) i) : u i = (a • u + b • v) i := by
  obtain ⟨hi,he⟩ := hi
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he ⊢
  rcases he with e|e
  · rw [e]
    exact le_antisymm (le_of_not_gt fun h => by
      linarith [mul_nonneg hb (hg i hi).1,mul_pos ha h]) (hf i hi).1
  rw [e]
  exact le_antisymm (hf i hi).2 (le_of_not_gt fun h => by
    linarith [mul_le_mul_of_nonneg_left (hg i hi).2 hb,mul_lt_mul_of_pos_left h ha])

theorem pinned_below (hc : u ∈ convexHull ℝ {v | v ∈ A.V ∧ ∀ i ∈ S, v i = 0 ∨ v i = 1})
    {d : ℝ} (hu : ∑ i ∈ T, u i < d) :
    ∃ v ∈ A.V, (∀ i ∈ S, v i = 0 ∨ v i = 1) ∧ (∀ i, Pin S u i → v i = u i) ∧
      ∑ i ∈ T, v i < d := by
  let K := {v : Func L | Effect S v ∧ ((∀ i, Pin S u i → v i = u i) → d ≤ ∑ i ∈ T, v i)}
  have cv : Convex ℝ K := by
    rintro f ⟨hf,ef⟩ g ⟨hg,eg⟩ a b ha hb hs
    refine ⟨?_,?_⟩
    · intro i hi
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact ⟨add_nonneg (mul_nonneg ha (hf i hi).1) (mul_nonneg hb (hg i hi).1),
        by linarith [mul_le_mul_of_nonneg_left (hf i hi).2 ha,
          mul_le_mul_of_nonneg_left (hg i hi).2 hb]⟩
    intro e
    have pin (i) (hi : Pin S u i) : Pin S (a • f + b • g) i :=
      ⟨hi.1,by rw [e _ hi]; exact hi.2⟩
    have h1 : a*d ≤ a * ∑ i ∈ T, f i := by
      rcases ha.eq_or_lt with h|h
      · simp [← h]
      exact mul_le_mul_of_nonneg_left (ef (fun i hi =>
        (pin_at_left hf hg h hb hs (pin i hi)).trans (e _ hi))) ha
    have h2 : b*d ≤ b * ∑ i ∈ T, g i := by
      rcases hb.eq_or_lt with h|h
      · simp [← h]
      apply mul_le_mul_of_nonneg_left _ hb
      apply eg
      intro i hi
      have hp := pin i hi
      rw [add_comm] at hp
      rw [pin_at_left hg hf h ha ((add_comm _ _).trans hs) hp,add_comm,e _ hi]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact le_trans (by rw [← add_mul,hs,one_mul]) (add_le_add h1 h2)
  by_contra! hn
  have hu' : u ∈ K := by
    refine convexHull_min ?_ cv hc
    rintro v ⟨hv,hb⟩
    refine ⟨?_,hn v hv hb⟩
    intro i hi
    rcases hb i hi with e|e <;> simp [e]
  exact hu.not_ge (hu'.2 (fun _ _ => rfl))

#print axioms pinned_below
end Winter.Cloud
