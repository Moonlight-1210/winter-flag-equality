import NumericalBauer
import NumericalFiniteRetracts
/-! The initial-interval faces as literal compact probability simplices,
including their homeomorphisms, extremal boundaries and strict nesting. -/
noncomputable section
open Set MeasureTheory
namespace Winter.Numerical.Five.Threshold
open States
set_option backward.isDefEq.respectTransparency false

theorem edge_closed (p : unitInterval) : IsClosed (edge p) := by
  rw [isClosed_sum_iff]
  exact ⟨isClosed_le continuous_snd continuous_const,
    show IsClosed (Set.univ : Set (Fin 5)) from isClosed_univ⟩

instance edge_compact (p : unitInterval) : CompactSpace (edge p) :=
  isCompact_iff_compactSpace.mp (edge_closed p).isCompact

local instance edge_measurable (p : unitInterval) : MeasurableSpace (edge p) := borel _
local instance edge_borel (p : unitInterval) : BorelSpace (edge p) := ⟨rfl⟩

def edgeMap (p : unitInterval) : C(edge p,Ω) := ⟨Subtype.val,continuous_subtype_val⟩

theorem edge_onto (s : ℝ) (p : unitInterval) (hp : p < 1)
    (f : C(edge p,ℝ)) : ∃ x, ∀ z, embed s x (edgeMap p z) = f z := by
  let j₁ (k : J) : C(Iic p,edge p) :=
    ⟨fun t => ⟨.inl (k,t),t.property⟩,by fun_prop⟩
  let j₂ (i : Fin 5) : edge p := ⟨.inr i,trivial⟩
  let y : Input p := (fun k => f.comp (j₁ k),fun i => f (j₂ i))
  obtain ⟨x,hx⟩ := onto s p hp y
  obtain ⟨h₀,h₁⟩ := (restrict_iff _ _ _ _).mp hx
  refine ⟨x,?_⟩
  rintro ⟨(⟨k,t⟩|i),ht⟩
  · exact h₁ k ⟨t,ht⟩
  exact h₀ i

theorem probability_simplex (s : ℝ) (p : unitInterval) (hp : p < 1) :
    Bauer (embed s) (edgeMap p) (edge p) :=
  bauer _ _ (finite_interpolation s) Subtype.range_coe (edge_onto s p hp)

theorem infinite (s : ℝ) (p : unitInterval) (hp : 0 < p) :
    ¬ FiniteDimensional ℝ (vectorSpan ℝ (face s p)) := by
  intro hd
  let i (t : unitInterval) : Ω := .inl (default,t)
  have h := finite_preimage (embed s) (finite_interpolation s) hd
  have hf := h.preimage (f := i)
    (fun _ _ _ _ he => congrArg Prod.snd (Sum.inl.inj he))
  apply Icc_infinite hp
  exact hf.subset (fun t ht => point_hull (embed s)
    (show i t ∈ edge p from ht.2))

theorem nested (s : ℝ) (p q : unitInterval) (hq : q < 1) :
    face s p ⊆ face s q ↔ p ≤ q := by
  constructor
  · intro h
    let z : Ω := .inl (default,p)
    have hz : point (embed s) z ∈ face s q :=
      h (point_hull _ (show z ∈ edge p from le_refl p))
    have he : point (embed s) z ∈ (K (embed s)).extremePoints ℝ := by
      rw [extreme_eq _ (finite_interpolation s)]
      exact mem_range_self _
    have hh : point (embed s) z ∈ (hull (embed s) (edge q)).extremePoints ℝ :=
      inter_extremePoints_subset_extremePoints_of_subset (hull_sub _) ⟨hz,he⟩
    rw [(probability_simplex s q hq).2.1] at hh
    obtain ⟨x,hx,hx'⟩ := hh
    have h' := (independent _ (finite_interpolation s)).injective hx'
    rw [h'] at hx
    exact hx
  intro h
  apply closure_mono
  apply convexHull_mono
  apply image_mono
  rintro (⟨i,t⟩|k) ht
  · exact le_trans (show t ≤ p from ht) h
  exact trivial

#print axioms probability_simplex
#print axioms infinite
#print axioms nested


set_option maxHeartbeats 2400000 in
theorem unbounded (s k : ℝ) :
    ∃ p : unitInterval, 0 < p ∧ p < 1 ∧
      ∃ f : faceA (embed s) (edge p), ‖f‖ ≤ 1 ∧ ∀ g : A (embed s), OnHull g f → k < ‖g‖ := by
  let t := max 1 k
  have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  have hd : 0 < 1+t := by positivity
  have h₀ : 0 < t/(1+t) := by positivity
  have h₁ : t/(1+t) < 1 := (div_lt_one hd).mpr (by linarith)
  let p : unitInterval := ⟨t/(1+t),h₀.le,h₁.le⟩
  obtain ⟨f,hf,h⟩ := hard_datum s p h₁
  refine ⟨p,h₀,h₁,f,hf,?_⟩
  intro g hg
  apply lt_of_le_of_lt (le_max_right (1:ℝ) k)
  apply lt_trans _ (h g hg)
  rw [lt_div_iff₀ (sub_pos.mpr (show (p:ℝ) < 1 from h₁))]
  have he : t*(1-(p:ℝ)) = p := by
    change t*(1-t/(1+t)) = t/(1+t)
    field_simp
    ring
  rw [he]
  linarith

/-- Full geometric and operator conclusions for one parameter. -/
structure Profile (s r : ℝ) : Prop where
  realized : Realizes (embed s) r
  finite_retracts : FiniteRetracts (embed s)
  exposed_faces : ∀ p, IsExposed ℝ (K (embed s)) (face s p)
  probabilities : ∀ p, p < 1 → Bauer (embed s) (edgeMap p) (edge p)
  dimensions : ∀ p, 0 < p → ¬ FiniteDimensional ℝ (vectorSpan ℝ (face s p))
  nested_faces : ∀ p q, q < 1 → (face s p ⊆ face s q ↔ p ≤ q)
  contracts : ∀ p : unitInterval, (p:ℝ) < 1/400008 → AffineRetract (embed s) (face s p)
  costs : ∀ p : unitInterval, p < 1 → ∀ k : ℝ,
    (IndividualLift (embed s) (edge p) k ↔ 1 ≤ k ∧ 50000/50001 + (p:ℝ) < (1-p)*k) ∧
    (LinearLift (embed s) (edge p) k ↔ 1 ≤ k ∧ 50000/50001 + (p:ℝ) < (1-p)*k)
  large_costs : ∀ k : ℝ, ∃ p : unitInterval, 0 < p ∧ p < 1 ∧
    ∃ f : faceA (embed s) (edge p), ‖f‖ ≤ 1 ∧ ∀ g : A (embed s), OnHull g f → k < ‖g‖

theorem profile (s : ℝ) : Profile s (index (Example s)) := by
  refine ⟨realization_at s,fixed_retracts s,exposed s,probability_simplex s,infinite s,nested s,
    ?_,exact_costs s,unbounded s⟩
  intro p hp
  have h : p < 1 := show (p:ℝ) < 1 by linarith
  exact (affine_retraction s p h).mpr (retracts_sufficient s p hp)

theorem family {r : ℝ} (hl : 28/59 ≤ r) (hr : r ≤ 50000/50001) :
    ∃ s ∈ Icc (0:ℝ) 1, Profile s r := by
  obtain ⟨s,hs,he,_⟩ := fixed_profile_continuum hl hr
  exact ⟨s,hs,he ▸ profile s⟩

theorem initial_profile :
    Profile 0 (50000/50001) ∧ ∀ p : unitInterval, p < 1 →
      (AffineRetract (embed 0) (face 0 p) ↔ (p:ℝ) < 1/400008) :=
  ⟨index_exact.1 ▸ profile 0,threshold⟩

#print axioms profile
#print axioms family
#print axioms initial_profile
end Winter.Numerical.Five.Threshold
