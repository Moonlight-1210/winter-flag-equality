import WinterPolarChart
import WinterDualTransfer

/-!
The synchronized product itself is full and origin-symmetric under
the two top-layer span conditions and the two Hanner hypotheses.
No interior or closedness assumptions on the synchronized body enter
the passage to the paired polar.
-/
noncomputable section
open Set Module WinterPolar WinterSlices
open scoped Classical Pointwise
namespace Winter.PolarFactor

section
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {K : Set (ℝ × E)} {L : Set (ℝ × F)}

private theorem top_nonempty (h : Submodule.span ℝ {z ∈ K | z.1 = 1} = ⊤) :
    ∃ x : E, (1,x) ∈ K := by
  by_contra! hn
  have he : {z ∈ K | z.1 = 1} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨t,x⟩ ⟨hx,ht⟩
    change t = 1 at ht
    subst t
    exact hn x hx
  rw [he,Submodule.span_empty] at h
  exact bot_ne_top h

/-- Synchronizing any two linearly spanning height-one layers still
spans the entire space. No convexity hypothesis is used. -/
theorem sync_span (hk : Submodule.span ℝ {z ∈ K | z.1 = 1} = ⊤)
    (hl : Submodule.span ℝ {z ∈ L | z.1 = 1} = ⊤) :
    Submodule.span ℝ (sync K L) = ⊤ := by
  obtain ⟨a,ha⟩ := top_nonempty hk
  obtain ⟨b,hb⟩ := top_nonempty hl
  let W := Submodule.span ℝ (sync K L)
  let f : (ℝ × E) →ₗ[ℝ] (ℝ × E × F) :=
    { toFun := fun z => (z.1,z.2,z.1 • b)
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp [mul_smul] }
  let g : (ℝ × F) →ₗ[ℝ] (ℝ × E × F) :=
    { toFun := fun z => (z.1,z.1 • a,z.2)
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp [mul_smul] }
  have hf : Submodule.span ℝ {z ∈ K | z.1 = 1} ≤ W.comap f := by
    apply Submodule.span_le.mpr
    rintro ⟨t,x⟩ ⟨hx,ht⟩
    change t = 1 at ht
    subst t
    change ((1:ℝ),x,(1:ℝ) • b) ∈ W
    rw [one_smul]
    exact Submodule.subset_span (show ((1:ℝ),x,b) ∈ sync K L from ⟨hx,hb⟩)
  have hg : Submodule.span ℝ {z ∈ L | z.1 = 1} ≤ W.comap g := by
    apply Submodule.span_le.mpr
    rintro ⟨t,y⟩ ⟨hy,ht⟩
    change t = 1 at ht
    subst t
    change ((1:ℝ),(1:ℝ) • a,y) ∈ W
    rw [one_smul]
    exact Submodule.subset_span (show ((1:ℝ),a,y) ∈ sync K L from ⟨ha,hy⟩)
  rw [hk] at hf
  rw [hl] at hg
  apply top_unique
  rintro ⟨t,x,y⟩ _
  have hf' : f (t,x) ∈ W := hf Submodule.mem_top
  have hg' : g (0,y-t • b) ∈ W := hg Submodule.mem_top
  simpa [f,g] using W.add_mem hf' hg'

end
universe u
variable {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set (ℝ × StrongDual ℝ E)} {L : Set (ℝ × StrongDual ℝ F)}

/-- The synchronized product cannot be sharp in the nonproduct case. -/
theorem sync_not_extends
    (hk : Hanner K) (hnk : ¬ ProductShape K)
    (hrk : 1 < finrank ℝ (ℝ × E)) (hbk : ∀ z ∈ K, z.1 ≤ 1)
    (hsk : Submodule.span ℝ {z ∈ K | z.1 = 1} = ⊤)
    (hl : Hanner L) (hnl : ¬ ProductShape L)
    (hrl : 1 < finrank ℝ (ℝ × F)) (hbl : ∀ z ∈ L, z.1 ≤ 1)
    (hsl : Submodule.span ℝ {z ∈ L | z.1 = 1} = ⊤)
    (hfin : FiniteHull (sync K L)) :
    ¬ ExtendsEffects (sync K L) := by
  have h0 : 0 ∈ sync K L := ⟨hk.central.zero,hl.central.zero⟩
  have hf : vectorSpan ℝ (sync K L) = ⊤ := by
    rw [Hanner.span_of_zero h0,sync_span hsk hsl]
  have hs : ∀ z ∈ sync K L, -z ∈ sync K L :=
    fun _ hz => ⟨hk.central.symm _ hz.1,hl.central.symm _ hz.2⟩
  exact fun he => two_hanner_obstruction hk hnk hrk hbk hsk hl hnl hrl hbl hsl
    (sync_extends_polar hfin ⟨0,h0⟩ hf hs he)

#print axioms sync_span
#print axioms sync_not_extends
end Winter.PolarFactor

