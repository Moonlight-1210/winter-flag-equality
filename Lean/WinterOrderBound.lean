import WinterEnvelope

/-! A norm-preserving extension of a difference functional
gives a positive majorant of exactly half its norm. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F : Finset L} {x y : L}

private theorem jordan {I : Type*} [Fintype I] (g : StrongDual ℝ (I → ℝ)) (hg : g 1 = 0) :
    ∃ p : (I → ℝ) →ₗ[ℝ] ℝ, 2 * p 1 ≤ ‖g‖ ∧
      (∀ u : I → ℝ, (∀ i, 0 ≤ u i) → 0 ≤ p u) ∧
      (∀ u : I → ℝ, (∀ i, 0 ≤ u i) → g u ≤ p u) := by
  let c (i : I) := g (Pi.single i (1:ℝ))
  let p : (I → ℝ) →ₗ[ℝ] ℝ := ∑ i : I, max (c i) 0 • LinearMap.proj i
  have he (f : I → ℝ) : p f = ∑ i, max (c i) 0 * f i := by
    simp [p,LinearMap.sum_apply]
  have eg (f : I → ℝ) : g f = ∑ i, c i * f i := by
    have h : ∑ i : I, f i • (Pi.single i (1:ℝ) : I → ℝ) = f := by
      ext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp
      · intro i _ hn
        simp [Pi.single_eq_of_ne hn.symm]
      simp
    simpa only [c,map_sum,map_smul,smul_eq_mul,mul_comm] using (congrArg g h).symm
  refine ⟨p,?_,?_,?_⟩
  · let f (i : I) := if 0 ≤ c i then (1:ℝ) else -1
    have hle : ‖f‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      unfold f
      split <;> norm_num
    have heq : 2 * p 1 = g f + g 1 := by
      rw [he,eg,eg,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.one_apply,f]
      split
      · rename_i hh
        rw [max_eq_left hh]
        ring
      rename_i hh
      rw [max_eq_right (le_of_not_ge hh)]
      ring
    rw [heq,hg,add_zero]
    exact (le_abs_self _).trans ((g.le_opNorm f).trans
      (mul_le_of_le_one_right (norm_nonneg g) hle))
  · intro u hu
    rw [he]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (hu i)
  intro u hu
  rw [he,eg]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hu i)

theorem TwoLevel.delta (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F) {v : Func L} (hv : v ∈ A.V) :
    (A.probe F x - A.probe F y) (A.rep F v hv) = v x - v y := by
  let w := A.prolong F (A.rep F v hv)
  change w.val x - w.val y = _
  exact ht.equal_diff hf (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
    (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2 w.property hv
    (fun j hj => by unfold w; rw [prolong_val _ _ _ _ hj,at_rep hj])

theorem TwoLevel.majorant (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F) :
    ∃ p : (F → ℝ) →ₗ[ℝ] ℝ, 2 * p 1 ≤ ‖A.probe F x - A.probe F y‖ ∧
      (∀ u : F → ℝ, (∀ i, 0 ≤ u i) → 0 ≤ p u) ∧
      (∀ v ∈ A.V, (∀ j ∈ F, 0 ≤ v j) → v x - v y ≤ p (fun i : F => v i)) := by
  obtain ⟨g,he,hn⟩ := exists_extension_norm_eq (A.Space F) (A.probe F x - A.probe F y)
  have hv (v : Func L) (hv : v ∈ A.V) : g (fun i : F => v i) = v x - v y :=
    (he (A.rep F v hv)).trans (ht.delta hf hx hy hv)
  have h1 : g 1 = 0 := (hv 1 A.unit).trans (sub_self (1:ℝ))
  obtain ⟨p,hp,hp0,hpg⟩ := jordan g h1
  refine ⟨p,hp.trans_eq hn,hp0,?_⟩
  intro v hw h
  exact (hv v hw).symm.trans_le (hpg _ (fun i => h _ i.property))

#print axioms TwoLevel.delta
#print axioms TwoLevel.majorant
end Winter.Cloud
