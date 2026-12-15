import NumericalFamilyProfile
import NumericalBauerProfile

/-!
The state space of a family with two pure cube rows. This uses the same compact
boundary and the same nested initial-interval sets as the first graph.
-/
noncomputable section
open Set MeasureTheory
namespace Winter.Numerical.Five.Family
open MeanGraph States
open Threshold (edge edge_nonempty edgeMap)
set_option backward.isDefEq.respectTransparency false
local instance family_compact (p : unitInterval) : CompactSpace (Iic p) :=
  isCompact_iff_compactSpace.mp isClosed_Iic.isCompact
local instance family_measurable (p : unitInterval) : MeasurableSpace (edge p) := borel _
local instance family_borel (p : unitInterval) : BorelSpace (edge p) := ⟨rfl⟩

theorem on_core {s : Rows} (H : Good s) (i : Fin 5) (v w : Fin 5 → ℝ) :
    s i (core v,core w) = (1+1/100000)*v i - 1/100000*w i := by
  rw [H.on_core]
  ring

def values (s : Rows) (x : Space s) : C(Ω,ℝ) :=
  ⟨Sum.elim (fun p : J × unitInterval => R U D s x p.1 p.2)
    (fun i => Q U D s i x),
    continuous_sumElim.mpr ⟨((show Continuous (R U D s x) from
      continuous_of_discreteTopology).comp continuous_fst).eval continuous_snd,
      continuous_of_discreteTopology⟩⟩

theorem values_norm (s : Rows) (x : Space s) : ‖values s x‖ = ‖x‖ := by
  have h := norming U D s x
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    obtain ⟨hr,hq⟩ := (h _).mp le_rfl
    rintro (⟨j,p⟩|i)
    · exact ((R U D s x j).norm_coe_le_norm p).trans
        ((norm_le_pi_norm _ j).trans hr)
    rw [Real.norm_eq_abs]
    exact hq i
  apply (h _).mpr
  constructor
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    exact fun p => (values s x).norm_coe_le_norm (.inl (j,p))
  intro i
  rw [← Real.norm_eq_abs]
  exact (values s x).norm_coe_le_norm (.inr i)

def embed (s : Rows) : Space s →ₗᵢ[ℝ] C(Ω,ℝ) :=
  { toFun := values s
    map_add' := by
      intro x y
      ext p
      rcases p with ⟨j,t⟩|i
      · change R U D s (x+y) j t = _
        rw [map_add]
        rfl
      change Q U D s i (x+y) = _
      rw [map_add]
      rfl
    map_smul' := by
      intro c x
      ext p
      rcases p with ⟨j,t⟩|i
      · change R U D s (c • x) j t = _
        rw [map_smul]
        rfl
      change Q U D s i (c • x) = _
      rw [map_smul]
      rfl
    norm_map' := values_norm s }

def face (s : Rows) (p : unitInterval) := hull (embed s) (edge p)

def restrict (s : Rows) (p : unitInterval) : Space s →L[ℝ] Input p :=
  let e : C(Iic p,unitInterval) := ⟨Subtype.val,continuous_subtype_val⟩
  let F := ContinuousLinearMap.pi (fun j : J =>
    (ContinuousMap.compCLM ℝ ℝ e).comp ((ContinuousLinearMap.proj j).comp (R U D s)))
  F.prod (ContinuousLinearMap.pi (Q U D s))

theorem restrict_iff (s : Rows) (p : unitInterval) (x : Space s) (y : Input p) :
    restrict s p x = y ↔ (∀ i, Q U D s i x = y.2 i) ∧
      (∀ j, ∀ z : Iic p, R U D s x j z = y.1 j z) := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  exact fun h => Prod.ext (funext (fun j => ContinuousMap.ext (h.2 j))) (funext h.1)

theorem restriction (s : Rows) (p : unitInterval) :
    Restriction (embed s) (edge p) (restrict s p) := by
  intro x t ht
  rw [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg ht,pi_norm_le_iff_of_nonneg ht]
  constructor
  · rintro ⟨hr,hq⟩ (⟨j,z⟩|i) hp
    · rw [← Real.norm_eq_abs]
      exact (((restrict s p x).1 j).norm_coe_le_norm ⟨z,hp⟩).trans (hr j)
    rw [← Real.norm_eq_abs]
    exact hq i
  intro h
  constructor
  · intro j
    rw [ContinuousMap.norm_le _ ht]
    intro z
    rw [Real.norm_eq_abs]
    exact h (.inl (j,z)) z.property
  intro i
  rw [Real.norm_eq_abs]
  exact h (.inr i) trivial

theorem onto {s : Rows} (H : Good s) (p : unitInterval) (hp : p < 1) : Function.Surjective (restrict s p) := by
  have hp' : 0 < 1 - (p : ℝ) := sub_pos.mpr hp
  let k := max 1 (3/(1-(p:ℝ)))
  have hk : 50000/50001 + (p:ℝ) < (1-p) * k := by
    have h : 3/(1-(p:ℝ)) ≤ k := le_max_right _ _
    rw [div_le_iff₀ hp'] at h
    linarith
  obtain ⟨T,_,hT⟩ := (interpolates_iff H p hp k (le_max_left _ _)).mpr hk
  exact fun y => ⟨T y,(restrict_iff s p _ _).mpr (hT y)⟩

theorem has_unit {s : Rows} (H : Good s) : ∃ e : Space s, embed s e = 1 := by
  obtain ⟨e,_,he,hq⟩ := Family.unital H
  refine ⟨e,?_⟩
  ext x
  rcases x with ⟨j,t⟩|i
  · exact he j t
  exact hq i

theorem exposed {s : Rows} (H : Good s) (p : unitInterval) : IsExposed ℝ (K (embed s)) (face s p) := by
  obtain ⟨e,he⟩ := has_unit H
  obtain ⟨b,hb,_,_,h⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ
    (isClosed_Iic (a := p)).isCompact isClosed_Iic.isGδ isClosed_empty (disjoint_empty _)
  have h₁ (z : unitInterval) : z ≤ p ↔ b z = 1 := by
    change z ∈ Iic p ↔ _
    rw [hb]
    rfl
  let c := mean U (1-b)
  let v : Fin 5 → ℝ := fun _ => c
  let w : Fin 5 → ℝ := fun _ => 100001*c
  let y := (core v,core w)
  let a (j : J) : ℝ := if j.1 then 1 else 100001
  let G (j : J) := a j • (1-b)
  have hG (j) : mean U (G j) = D y j := by
    rcases j with ⟨u,d,f,i⟩
    unfold G
    rw [map_smul,smul_eq_mul,D_apply]
    cases u <;> simp [a,y,core,weight,pt,c,v,w]
  let x := pack U D s y G hG
  have hv (j) (t) : embed s (e-x) (.inl (j,t)) = 1-a j*(1-b t) := by
    rw [map_sub,he,ContinuousMap.sub_apply,ContinuousMap.one_apply]
    rfl
  apply hull_exposed (embed s) (edge_nonempty p) (x := e-x)
  · rintro (⟨j,t⟩|i) ht
    · rw [hv,(h₁ t).mp ht]
      ring
    rw [map_sub,he,ContinuousMap.sub_apply,ContinuousMap.one_apply]
    change 1-s i (core v,core w) = 1
    rw [on_core H]
    unfold v w
    ring
  rintro (⟨j,t⟩|i) ht
  · rw [hv]
    have ha : 0 < a j := by unfold a; split <;> norm_num
    exact sub_lt_self _ (mul_pos ha (sub_pos.mpr ((h t).2.lt_of_ne (mt (h₁ t).mpr ht))))
  exact (ht trivial).elim

theorem finite_interpolation {s : Rows} (H : Good s) : States.Interpolates (embed s) := by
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
  obtain ⟨x,hx,hq,h₁,h₂⟩ := MeanGraph.strict U D _ (cube H)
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
  change |Q U D s i x| < 1
  rw [hq,show g (.inr i) = 0 from dif_neg hp]
  norm_num

theorem realization_at {s : Rows} (H : Good s) : Realizes (embed s) (index (Space s)) := by
  obtain ⟨e,he⟩ := has_unit H
  have hn : Nontrivial (Space s) := nontrivial_of_ne e 0 (by
    intro h
    rw [h,map_zero] at he
    exact zero_ne_one he)
  exact realized (embed s) (finite_interpolation H) he

theorem linear {s : Rows} (H : Good s) (p : unitInterval) (hp : p < 1) (k : ℝ) (hk : 1 ≤ k) :
    LinearLift (embed s) (edge p) k ↔ 50000/50001 + (p:ℝ) < (1-p)*k := by
  obtain ⟨e,he⟩ := has_unit H
  rw [linear_iff (restriction s p) (edge_nonempty p) he (onto H p hp),
    ← interpolates_iff H p hp k hk]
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
theorem hard_datum {s : Rows} (H : Good s) (p : unitInterval) (hp : p < 1) :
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
  refine transport_datum (restriction s p) (edge_nonempty p) (has_unit H).choose_spec (onto H p hp) y hy ?_
  intro x hx
  obtain ⟨hq,hr⟩ := (restrict_iff s p x y).mp hx
  exact strict_cost H p hp x hq (fun j z hz => hr j ⟨z,hz⟩)

theorem individual {s : Rows} (H : Good s) (p : unitInterval) (hp : p < 1) (k : ℝ) (hk : 1 ≤ k) :
    IndividualLift (embed s) (edge p) k ↔ 50000/50001 + (p:ℝ) < (1-p)*k := by
  refine ⟨?_,fun hh => ((linear H p hp k hk).mpr hh).individual⟩
  intro h
  obtain ⟨f,hf,hh⟩ := hard_datum H p hp
  obtain ⟨g,hg,hf'⟩ := h f hf
  rw [mul_comm]
  exact (div_lt_iff₀ (sub_pos.mpr (show (p:ℝ) < 1 from hp))).mp ((hh g hf').trans_le hg)

theorem cost_nontrivial (s : Rows) (p : unitInterval) (k : ℝ)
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

theorem exact_costs {s : Rows} (H : Good s) (p : unitInterval) (hp : p < 1) (k : ℝ) :
    (IndividualLift (embed s) (edge p) k ↔ 1 ≤ k ∧ 50000/50001 + (p:ℝ) < (1-p)*k) ∧
    (LinearLift (embed s) (edge p) k ↔ 1 ≤ k ∧ 50000/50001 + (p:ℝ) < (1-p)*k) := by
  constructor
  · constructor
    · intro h
      have hk := cost_nontrivial s p k h
      exact ⟨hk,(individual H p hp k hk).mp h⟩
    exact fun h => (individual H p hp k h.1).mpr h.2
  constructor
  · intro h
    have hk := cost_nontrivial s p k h.individual
    exact ⟨hk,(linear H p hp k hk).mp h⟩
  exact fun h => (linear H p hp k h.1).mpr h.2

theorem edge_onto {s : Rows} (H : Good s) (p : unitInterval) (hp : p < 1)
    (f : C(edge p,ℝ)) : ∃ x, ∀ z, embed s x (edgeMap p z) = f z := by
  let j₁ (k : J) : C(Iic p,edge p) :=
    ⟨fun t => ⟨.inl (k,t),t.property⟩,by fun_prop⟩
  let j₂ (i : Fin 5) : edge p := ⟨.inr i,trivial⟩
  let y : Input p := (fun k => f.comp (j₁ k),fun i => f (j₂ i))
  obtain ⟨x,hx⟩ := onto H p hp y
  obtain ⟨h₀,h₁⟩ := (restrict_iff _ _ _ _).mp hx
  refine ⟨x,?_⟩
  rintro ⟨(⟨k,t⟩|i),ht⟩
  · exact h₁ k ⟨t,ht⟩
  exact h₀ i

theorem probability_simplex {s : Rows} (H : Good s) (p : unitInterval) (hp : p < 1) :
    Bauer (embed s) (edgeMap p) (edge p) :=
  bauer _ _ (finite_interpolation H) Subtype.range_coe (edge_onto H p hp)

theorem infinite {s : Rows} (H : Good s) (p : unitInterval) (hp : 0 < p) :
    ¬ FiniteDimensional ℝ (vectorSpan ℝ (face s p)) := by
  intro hd
  let i (t : unitInterval) : Ω := .inl (default,t)
  have h := finite_preimage (embed s) (finite_interpolation H) hd
  have hf := h.preimage (f := i)
    (fun _ _ _ _ he => congrArg Prod.snd (Sum.inl.inj he))
  apply Icc_infinite hp
  exact hf.subset (fun t ht => point_hull (embed s)
    (show i t ∈ edge p from ht.2))

theorem nested {s : Rows} (H : Good s) (p q : unitInterval) (hq : q < 1) :
    face s p ⊆ face s q ↔ p ≤ q := by
  constructor
  · intro h
    let z : Ω := .inl (default,p)
    have hz : point (embed s) z ∈ face s q :=
      h (point_hull _ (show z ∈ edge p from le_refl p))
    have he : point (embed s) z ∈ (K (embed s)).extremePoints ℝ := by
      rw [extreme_eq _ (finite_interpolation H)]
      exact mem_range_self _
    have hh : point (embed s) z ∈ (hull (embed s) (edge q)).extremePoints ℝ :=
      inter_extremePoints_subset_extremePoints_of_subset (hull_sub _) ⟨hz,he⟩
    rw [(probability_simplex H q hq).2.1] at hh
    obtain ⟨x,hx,hx'⟩ := hh
    have h' := (independent _ (finite_interpolation H)).injective hx'
    rw [h'] at hx
    exact hx
  intro h
  apply closure_mono
  apply convexHull_mono
  apply image_mono
  rintro (⟨i,t⟩|k) ht
  · exact le_trans (show t ≤ p from ht) h
  exact trivial

set_option maxHeartbeats 2400000 in
theorem unbounded {s : Rows} (H : Good s) (k : ℝ) :
    ∃ p : unitInterval, 0 < p ∧ p < 1 ∧
      ∃ f : faceA (embed s) (edge p), ‖f‖ ≤ 1 ∧ ∀ g : A (embed s), OnHull g f → k < ‖g‖ := by
  let t := max 1 k
  have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  have hd : 0 < 1+t := by positivity
  have h₀ : 0 < t/(1+t) := by positivity
  have h₁ : t/(1+t) < 1 := (div_lt_one hd).mpr (by linarith)
  let p : unitInterval := ⟨t/(1+t),h₀.le,h₁.le⟩
  obtain ⟨f,hf,h⟩ := hard_datum H p h₁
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

theorem finite_retracts {s : Rows} (H : Good s) : FiniteRetracts (embed s) := by
  intro F hF hf
  obtain ⟨S,hs,rfl⟩ := ((realization_at H).classification F).mp hf
  have hh : S.Nonempty := by
    by_contra! he
    rw [he,image_empty,convexHull_empty] at hF
    exact not_nonempty_empty hF
  exact graph_retract s (embed s) id (fun _ _ _ => rfl) (fun _ _ => rfl)
    (by norm_num : (0:ℝ) < 1/100000) (on_core H) hs hh

#print axioms finite_retracts
#print axioms probability_simplex
#print axioms exact_costs
#print axioms nested
#print axioms unbounded
end Winter.Numerical.Five.Family
