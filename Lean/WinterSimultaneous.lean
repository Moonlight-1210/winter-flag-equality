import WinterHamming

/-! Linear extension of all data on a simplex facet at once. The
threshold is the radius of the binary columns in the ambient ℓ¹ metric. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {F S : Finset L} {r : L → Func L}

def LinearLiftBound (A : Cloud L) (S F : Finset L) (a : ℝ) : Prop :=
  ∃ R : (F → ℝ) →ₗ[ℝ] Func L, (∀ u, R u ∈ A.V) ∧
    (∀ u (i : F), R u i = u i) ∧
    ∀ u, (∀ i, |u i| ≤ 1) → ∀ z ∈ S, |R u z| ≤ a

theorem LinearLiftBound.scalar {a : ℝ} (h : A.LinearLiftBound S F a) :
    A.LiftBound S F a := by
  obtain ⟨R,hv,he,hb⟩ := h
  intro u _ hu
  let f : F → ℝ := fun i => u i
  exact ⟨R f,hv f,fun i hi => he f ⟨i,hi⟩,hb f (fun i => hu _ i.property)⟩

private theorem delta_expand (R : (F → ℝ) →ₗ[ℝ] Func L) (u : F → ℝ) (z : L) :
    R u z = ∑ i : F, u i * R (Pi.single i 1) z := by
  have he : ∑ i : F, u i • (Pi.single i (1:ℝ) : F → ℝ) = u := by
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hn
      simp [Pi.single_eq_of_ne hn.symm]
    simp
  have h := congrArg (fun v => R v z) he
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h.symm

theorem linearLiftBound_iff_radius (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (h : A.BinaryBarycentric S F r) (a : ℝ) :
    A.LinearLiftBound S F a ↔ 1 ≤ a ∧
      ∃ c : F → ℝ, ∀ z ∈ S \ F, (∑ i : F, |r i z - c i|) ≤ a := by
  constructor
  · intro hL
    refine ⟨((liftBound_iff_columns ht hf h a).mp hL.scalar).1,?_⟩
    obtain ⟨R,hv,he,hb⟩ := hL
    obtain ⟨y,hy⟩ := Finset.sdiff_nonempty.mpr hf.2.1.2
    obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
    let c : F → ℝ := fun i => r i y - R (Pi.single i 1) y
    refine ⟨c,?_⟩
    intro z hz
    obtain ⟨hz,hzf⟩ := Finset.mem_sdiff.mp hz
    have coeff (i : F) : R (Pi.single i 1) z = r i z - c i := by
      have heq (j) (hj : j ∈ F) : R (Pi.single i 1) j = r i j := by
        rw [(h i i.property).2.2 j hj]
        have hj' := he (Pi.single i 1) ⟨j,hj⟩
        by_cases eq : i.val = j
        · subst j
          simpa using hj'
        have ne : (⟨j,hj⟩ : F) ≠ i := fun e => eq (congrArg Subtype.val e.symm)
        simpa [eq,Pi.single_eq_of_ne ne] using hj'
      have hd := ht.equal_diff hf hz hzf hy hyf (hv _) (h i i.property).1 heq
      unfold c
      linarith
    let u (i : F) : ℝ := if 0 ≤ r i z - c i then 1 else -1
    have hu (i) : |u i| ≤ 1 := by unfold u; split <;> norm_num
    have eq : R u z = ∑ i : F, |r i z - c i| := by
      rw [delta_expand]
      apply Finset.sum_congr rfl
      intro i hi
      rw [coeff]
      unfold u
      split
      · rename_i e
        rw [one_mul,abs_of_nonneg e]
      rename_i e
      rw [abs_of_neg (lt_of_not_ge e),neg_one_mul]
    exact eq.symm.trans_le (le_abs_self _ |>.trans (hb u hu z hz))
  rintro ⟨ha,c,hc⟩
  obtain ⟨g,hg,h0,h1⟩ := ht hf
  let row (i : F) := r i - c i • g
  let R : (F → ℝ) →ₗ[ℝ] Func L :=
    { toFun := fun u => ∑ i : F, u i • row i
      map_add' := by intro u v; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro d u; simp [Finset.smul_sum,mul_smul] }
  have val (u) (z) : R u z = ∑ i : F, u i * row i z := by
    change (∑ i : F, u i • row i) z = _
    rw [Finset.sum_apply]
    rfl
  have he (u) (j : F) : R u j = u j := by
    rw [val,Finset.sum_eq_single j]
    · simp [row,h0 _ j.property,(h j j.property).2.2 j j.property]
    · intro i _ hn
      have ne : i.val ≠ j.val := fun e => hn (Subtype.ext e)
      simp [row,h0 _ j.property,(h i i.property).2.2 j j.property,ne]
    simp
  refine ⟨R,fun u => A.V.sum_mem
    (fun i _ => A.V.smul_mem (u i) (A.V.sub_mem (h i i.property).1 (A.V.smul_mem _ hg))),
    he,?_⟩
  intro u hu z hz
  by_cases hzf : z ∈ F
  · exact (congrArg (fun t : ℝ => |t|) (he u ⟨z,hzf⟩)).trans_le ((hu _).trans ha)
  rw [val]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (hc z (Finset.mem_sdiff.mpr ⟨hz,hzf⟩)))
  apply Finset.sum_le_sum
  intro i _
  have er : row i z = r i z - c i := by simp [row,h1 z hz hzf]
  rw [er,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hu i)

#print axioms LinearLiftBound.scalar
#print axioms linearLiftBound_iff_radius
end Winter.Cloud
