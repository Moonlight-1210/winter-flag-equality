import WinterShadow

/-! Exact one-step equality for the volumes of restriction images. -/
noncomputable section
open scoped Classical
open MeasureTheory Set
namespace Winter.Shadow
variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ V] in
theorem volume_rigid {K B : Set V} (hk : IsCompact K) (hb : IsCompact B)
    (hc : Convex ℝ B) (hi : (interior B).Nonempty) (hs : K ⊆ B) :
    μ.real K ≤ μ.real B ∧ (μ.real K = μ.real B ↔ K = B) := by
  refine ⟨(ENNReal.toReal_le_toReal hk.measure_ne_top hb.measure_ne_top).mpr (measure_mono hs),
    ?_,fun h => congrArg _ h⟩
  intro he
  have he' : μ K = μ B :=
    (ENNReal.toReal_eq_toReal_iff' hk.measure_ne_top hb.measure_ne_top).mp he
  have hn : μ (B \ K) = 0 := by
    rw [measure_sdiff hs hk.measurableSet.nullMeasurableSet hk.measure_ne_top,he',tsub_self]
  have ht : interior B ⊆ K := by
    intro x hx
    by_contra h
    exact (isOpen_interior.sdiff hk.isClosed).measure_ne_zero μ ⟨x,hx,h⟩
      (measure_mono_null (show interior B \ K ⊆ B \ K from fun _ h => ⟨interior_subset h.1,h.2⟩) hn)
  have hcl := closure_minimal ht hk.isClosed
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hi,hb.isClosed.closure_eq] at hcl
  exact Subset.antisymm hs hcl

variable (S F : Finset I) (a : I → V →ₗ[ℝ] ℝ)

def window (r : V →ₗ[ℝ] ℝ) : Set V :=
  {u | r u ∈ Icc (0 : ℝ) 1 ∧ u ∈ body F a}

def Extend (p : V) : Prop :=
  ∀ u ∈ body F a, ∃ t : ℝ, u + t • p ∈ body S a

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem convex_window (r : V →ₗ[ℝ] ℝ) : Convex ℝ (window F a r) := by
  intro x hx y hy s t hs ht hst
  have line (f : V →ₗ[ℝ] ℝ) (h : f x ∈ Icc (0 : ℝ) 1) (k : f y ∈ Icc (0 : ℝ) 1) :
      f (s • x + t • y) ∈ Icc (0 : ℝ) 1 := by
    rw [map_add,map_smul,map_smul]
    exact convex_Icc _ _ h k hs ht hst
  exact ⟨line r hx.1 hy.1, fun i hi => line (a i) (hx.2 i hi) (hy.2 i hi)⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem interior_window {e p : V} {r : V →ₗ[ℝ] ℝ} (hr : r p = 1)
    (he : ∀ i ∈ F, a i e = 1) (hz : ∀ i ∈ F, a i p = 0) :
    (interior (window F a r)).Nonempty := by
  let u := (1/2 : ℝ) • e + ((1 - r e)/2) • p
  let U : Set V := (r ⁻¹' Ioo 0 1) ∩ ⋂ i ∈ F, a i ⁻¹' Ioo 0 1
  have ho : IsOpen U := (isOpen_Ioo.preimage r.continuous_of_finiteDimensional).inter
    (isOpen_biInter_finset fun i _ =>
      isOpen_Ioo.preimage (a i).continuous_of_finiteDimensional)
  have hs : U ⊆ window F a r := by
    intro w hw
    exact ⟨Ioo_subset_Icc_self hw.1,fun i hi =>
      Ioo_subset_Icc_self (mem_iInter₂.mp hw.2 i hi)⟩
  refine ⟨u,interior_maximal hs ho ?_⟩
  constructor
  · change r u ∈ Ioo (0 : ℝ) 1
    simp only [u,map_add,map_smul,smul_eq_mul,hr,mem_Ioo]
    constructor <;> linarith
  apply mem_iInter₂.mpr
  intro i hi
  change a i u ∈ Ioo (0 : ℝ) 1
  norm_num [u,hz i hi,he i hi]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem onto {p : V} {r : V →ₗ[ℝ] ℝ} (hr : r p = 1)
    (hfs : F ⊆ S) (hz : ∀ i ∈ F, a i p = 0) :
    cylinder p r (body S a) ⊆ window F a r ∧
    (cylinder p r (body S a) = window F a r ↔ Extend S F a p) := by
  have hs : cylinder p r (body S a) ⊆ window F a r := by
    rintro _ ⟨hw,v,hv,t,rfl⟩
    refine ⟨hw,fun i hi => ?_⟩
    simpa [hz i hi] using hv i (hfs hi)
  refine ⟨hs,?_,?_⟩
  · intro he u hu
    have hm : u + (-r u) • p ∈ window F a r := by
      refine ⟨by simp [hr],fun i hi => ?_⟩
      simpa [hz i hi] using hu i hi
    rw [← he] at hm
    obtain ⟨_,v,hv,t,ht⟩ := hm
    refine ⟨-r u - t,?_⟩
    rwa [sub_smul,← add_sub_assoc,ht,add_sub_cancel_right]
  intro h
  apply Subset.antisymm hs
  intro u hu
  obtain ⟨t,ht⟩ := h u hu.2
  exact ⟨hu.1,_,ht,-t,by simp⟩

theorem one_facet {e p : V} {r : V →ₗ[ℝ] ℝ} (hr : r p = 1)
    (he : ∀ i ∈ S, a i e = 1) (hfs : F ⊆ S) (hz : ∀ i ∈ F, a i p = 0)
    (hC : IsCompact (body S a)) (hW : IsCompact (window F a r)) :
    μ.real (cylinder p r (body S a)) ≤ μ.real (window F a r) ∧
    (μ.real (cylinder p r (body S a)) = μ.real (window F a r) ↔ Extend S F a p) := by
  obtain ⟨hs,hiff⟩ := onto S F a hr hfs hz
  obtain ⟨h1,h2⟩ := volume_rigid μ (compact_cylinder hC hr) hW (convex_window F a r)
    (interior_window F a hr (fun i hi => he i (hfs hi)) hz) hs
  exact ⟨h1,h2.trans hiff⟩

/-- A system of nonnegative slacks with a common weighted balance.
The inputs contain neither a volume inequality nor any extension property. -/
theorem recursion {J : Type*} (T : Finset J) (faces : J → Finset I)
    (p : J → V) (r : J → V →ₗ[ℝ] ℝ) (c : J → ℝ) (b : ℝ)
    {e : V} (he : ∀ i ∈ S, a i e = 1)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a i ≠ a j)
    (hC : IsCompact (body S a)) (hS : S.Nonempty)
    (hp : ∀ j ∈ T, ∀ i ∈ S, 0 ≤ a i (p j))
    (hne : ∀ j ∈ T, (active S a (p j)).Nonempty)
    (hr : ∀ j ∈ T, r j (p j) = 1) {r₀ : V →ₗ[ℝ] ℝ} (hr₀ : r₀ e = 1)
    (hs : ∀ i ∈ S, ∑ j ∈ T, c j * a i (p j) = b)
    (hf : ∀ j ∈ T, faces j ⊆ S) (hz : ∀ j ∈ T, ∀ i ∈ faces j, a i (p j) = 0)
    (hw : ∀ j ∈ T, IsCompact (window (faces j) a (r j))) (hc : ∀ j ∈ T, 0 < c j) :
    b * μ.real (cylinder e r₀ (body S a)) ≤ ∑ j ∈ T, c j * μ.real (window (faces j) a (r j)) ∧
    (b * μ.real (cylinder e r₀ (body S a)) = ∑ j ∈ T, c j * μ.real (window (faces j) a (r j))
      ↔ ∀ j ∈ T, Extend S (faces j) a (p j)) := by
  have step (j) (hj : j ∈ T) :=
    one_facet μ S (faces j) a (hr j hj) he (hf j hj) (hz j hj) hC (hw j hj)
  have hle := fun j hj => mul_le_mul_of_nonneg_left (step j hj).1 (hc j hj).le
  rw [← balance μ S a T p r c b he sep hC hS hp hne hr hr₀ hs]
  refine ⟨Finset.sum_le_sum hle,?_⟩
  rw [Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · exact fun h j hj => (step j hj).2.mp (mul_left_cancel₀ (hc j hj).ne' (h j hj))
  exact fun h j hj => congrArg (fun x => c j * x) ((step j hj).2.mpr (h j hj))

#print axioms volume_rigid
#print axioms one_facet
#print axioms recursion
end Winter.Shadow
