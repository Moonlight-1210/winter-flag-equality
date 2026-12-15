import NumericalFaceFunctions
import NumericalThresholdStates
import NumericalEndpoint
/-!
At the level of the full affine function spaces, both individual and
simultaneous linear extension have exactly the same admissible bounds.
The geometric retraction threshold can be strictly smaller.
-/
noncomputable section
open Set
namespace Winter.Numerical.Five.Threshold
open MeanGraph States
set_option backward.isDefEq.respectTransparency false
local instance profile_compact (p : unitInterval) : CompactSpace (Iic p) :=
  isCompact_iff_compactSpace.mp isClosed_Iic.isCompact

theorem finite_interpolation (s : ℝ) : States.Interpolates (embed s) := by
  classical
  intro A hA f hf
  let g (p : Ω) := if h : p ∈ A then f ⟨p,h⟩ else 0
  have hg (p : Ω) : |g p| ≤ 1 := by
    unfold g
    split
    · exact hf _
    norm_num
  let B (j : J) := {t : unitInterval | (Sum.inl (j,t) : Ω) ∈ A}
  have hB (j : J) : (B j).Finite := by
    apply hA.preimage (f := fun t : unitInterval => Sum.inl (j,t))
    intro x _ y _ he
    exact congrArg Prod.snd (Sum.inl.inj he)
  obtain ⟨x,hx,hq,h₁,h₂⟩ := strict U D _ (strict_cube s)
    (fun i => g (.inr i)) (fun i => hg _) B hB
    (fun j t => g (.inl (j,t))) (fun j t => hg _)
  refine ⟨x,hx,?_,?_⟩
  · rintro ⟨p,hp⟩
    have h : g p = f ⟨p,hp⟩ := dif_pos hp
    rcases p with ⟨j,t⟩|i
    · exact (h₁ j ⟨t,hp⟩).trans h
    exact (hq i).trans h
  rintro (⟨j,t⟩|i) hp
  · exact h₂ j t hp
  change |Q U D (adjust s) i x| < 1
  rw [hq,show g (.inr i) = 0 from dif_neg hp]
  norm_num


theorem realization_at (s : ℝ) : Realizes (embed s) (index (Example s)) := by
  obtain ⟨e,he⟩ := has_unit s
  have hn : Nontrivial (Example s) := nontrivial_of_ne e 0 (by
    intro h
    rw [h,map_zero] at he
    exact zero_ne_one he)
  exact realized (embed s) (finite_interpolation s) he

theorem linear (s : ℝ) (p : unitInterval) (hp : p < 1) (k : ℝ) (hk : 1 ≤ k) :
    LinearLift (embed s) (edge p) k ↔ 50000/50001 + (p:ℝ) < (1-p)*k := by
  obtain ⟨e,he⟩ := has_unit s
  rw [linear_iff (restriction s p) (edge_nonempty p) he (onto s p hp),
    ← interpolates_iff s p hp k hk]
  exact ⟨fun ⟨T,ht,hT⟩ => ⟨T,ht,fun y => (restrict_iff _ _ _ _).mp (hT y)⟩,
    fun ⟨T,ht,hT⟩ => ⟨T,ht,fun y => (restrict_iff _ _ _ _).mpr (hT y)⟩⟩

private theorem transport_datum {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] {D : X →ₗᵢ[ℝ] C(M,ℝ)}
    {s : Set M} {B : X →L[ℝ] Y} (hB : Restriction D s B) (hs : s.Nonempty)
    {e : X} (he : D e = 1) (honto : Function.Surjective B)
    {k : ℝ} (y : Y) (hy : ‖y‖ ≤ 1) (hbad : ∀ x, B x = y → k < ‖x‖) :
    ∃ f : faceA D s, ‖f‖ ≤ 1 ∧ ∀ g : A D, OnHull g f → k < ‖g‖ := by
  obtain ⟨L,J',h⟩ := models hB hs he honto
  refine ⟨J' y,by rwa [J'.norm_map],?_⟩
  intro g hg
  obtain ⟨x,rfl⟩ := L.surjective g
  rw [L.norm_map]
  exact hbad x ((h x y).mp hg)

set_option maxHeartbeats 2400000 in
theorem hard_datum (s : ℝ) (p : unitInterval) (hp : p < 1) :
    ∃ f : faceA (embed s) (edge p), ‖f‖ ≤ 1 ∧
      ∀ g : A (embed s), OnHull g f → (50000/50001 + (p:ℝ))/(1-p) < ‖g‖ := by
  let y : Input p := (fun j => ContinuousMap.const _ (obstruction_data j),target)
  have hy : ‖y‖ ≤ 1 := by
    rw [Prod.norm_def,max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_,target_le⟩
    intro j
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro z
    change ‖obstruction_data j‖ ≤ 1
    rw [Real.norm_eq_abs,obstruction_sign]
  refine transport_datum (restriction s p) (edge_nonempty p) (has_unit s).choose_spec (onto s p hp) y hy ?_
  intro x hx
  obtain ⟨hq,hr⟩ := (restrict_iff s p x y).mp hx
  exact strict_cost s p hp x hq (fun j z hz => hr j ⟨z,hz⟩)

theorem individual (s : ℝ) (p : unitInterval) (hp : p < 1) (k : ℝ) (hk : 1 ≤ k) :
    IndividualLift (embed s) (edge p) k ↔ 50000/50001 + (p:ℝ) < (1-p)*k := by
  refine ⟨?_,fun hh => ((linear s p hp k hk).mpr hh).individual⟩
  intro h
  obtain ⟨f,hf,hh⟩ := hard_datum s p hp
  obtain ⟨g,hg,hf'⟩ := h f hf
  rw [mul_comm]
  exact (div_lt_iff₀ (sub_pos.mpr (show (p:ℝ) < 1 from hp))).mp ((hh g hf').trans_le hg)




theorem cost_nontrivial (s : ℝ) (p : unitInterval) (k : ℝ)
    (h : IndividualLift (embed s) (edge p) k) : 1 ≤ k := by
  have h1 : (1 : C(hull (embed s) (edge p),ℝ)) ∈ faceA (embed s) (edge p) := by
    intro _ _ _ a b _ _ hab _
    simp only [ContinuousMap.one_apply,mul_one]
    exact hab.symm
  obtain ⟨g,hg,he⟩ := h ⟨1,h1⟩ (by
    change ‖(1:C(hull (embed s) (edge p),ℝ))‖ ≤ _
    exact (ContinuousMap.norm_le _ zero_le_one).mpr (fun _ => norm_one.le))
  obtain ⟨i,hi⟩ := edge_nonempty p
  let t : hull (embed s) (edge p) := ⟨point (embed s) i,point_hull (embed s) hi⟩
  have hn := (g.val.norm_coe_le_norm ⟨t.val,hull_sub (embed s) t.property⟩).trans hg
  rw [he t] at hn
  change ‖(1:ℝ)‖ ≤ k at hn
  rwa [norm_one] at hn

theorem exact_costs (s : ℝ) (p : unitInterval) (hp : p < 1) (k : ℝ) :
    (IndividualLift (embed s) (edge p) k ↔ 1 ≤ k ∧ 50000/50001 + (p:ℝ) < (1-p)*k) ∧
    (LinearLift (embed s) (edge p) k ↔ 1 ≤ k ∧ 50000/50001 + (p:ℝ) < (1-p)*k) := by
  constructor
  · constructor
    · intro h
      have hk := cost_nontrivial s p k h
      exact ⟨hk,(individual s p hp k hk).mp h⟩
    exact fun h => (individual s p hp k h.1).mpr h.2
  constructor
  · intro h
    have hk := cost_nontrivial s p k h.individual
    exact ⟨hk,(linear s p hp k hk).mp h⟩
  exact fun h => (linear s p hp k h.1).mpr h.2

/-- A fixed profile of all admissible norm bounds, with the numerical
index computed on the full continuous affine function space. -/
theorem realized_profile {r : ℝ} (hl : 28/59 ≤ r) (hr : r ≤ 50000/50001) :
    ∃ s ∈ Icc (0:ℝ) 1, Realizes (embed s) r ∧
      ∀ p : unitInterval, p < 1 →
        IsExposed ℝ (K (embed s)) (face s p) ∧
        ((p:ℝ) < 1/400008 → AffineRetract (embed s) (face s p)) ∧
        ∀ k : ℝ,
          (IndividualLift (embed s) (edge p) k ↔ 1 ≤ k ∧ 50000/50001 + (p:ℝ) < (1-p)*k) ∧
          (LinearLift (embed s) (edge p) k ↔ 1 ≤ k ∧ 50000/50001 + (p:ℝ) < (1-p)*k) := by
  obtain ⟨s,hs,he,_⟩ := fixed_profile_continuum hl hr
  exact ⟨s,hs,he ▸ realization_at s,fun p hp => ⟨exposed s p,
    fun h => (affine_retraction s p hp).mpr (retracts_sufficient s p h),exact_costs s p hp⟩⟩

theorem separates_on_affine :
    ∃ p : unitInterval, 0 < p ∧ p < 1 ∧ IsExposed ℝ (K (embed 0)) (face 0 p) ∧
      LinearLift (embed 0) (edge p) 1 ∧ ¬ AffineRetract (embed 0) (face 0 p) := by
  obtain ⟨p,hp,hp',h,hn⟩ := separated_thresholds
  exact ⟨p,hp,hp',exposed 0 p,(linear 0 p hp' 1 le_rfl).mpr ((interpolates_iff 0 p hp' _ le_rfl).mp h),
    mt (affine_retraction 0 p hp').mp hn⟩

#print axioms hard_datum
#print axioms exact_costs
#print axioms realized_profile
#print axioms separates_on_affine
end Winter.Numerical.Five.Threshold
