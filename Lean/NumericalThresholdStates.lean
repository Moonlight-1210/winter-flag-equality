import NumericalRetraction
import NumericalRetractFive

/-! The two thresholds realized by genuine closed convex hulls of
evaluations. The underlying five-observation graph has fixed positive
perturbation, including at parameter zero. -/
noncomputable section
open Set MeasureTheory
namespace Winter.Numerical.Five
namespace Threshold
open MeanGraph States
set_option backward.isDefEq.respectTransparency false
local instance initial_compact (p : unitInterval) : CompactSpace (Iic p) :=
  isCompact_iff_compactSpace.mp isClosed_Iic.isCompact

def values (s : ℝ) (x : Example s) : C(Ω,ℝ) :=
  ⟨Sum.elim (fun p : J × unitInterval => R U D (adjust s) x p.1 p.2)
    (fun i => Q U D (adjust s) i x),
    continuous_sumElim.mpr ⟨((show Continuous (R U D (adjust s) x) from
      continuous_of_discreteTopology).comp continuous_fst).eval continuous_snd,
      continuous_of_discreteTopology⟩⟩

theorem values_norm (s : ℝ) (x : Example s) : ‖values s x‖ = ‖x‖ := by
  have h := norming U D (adjust s) x
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    obtain ⟨hr,hq⟩ := (h _).mp le_rfl
    rintro (⟨j,p⟩|i)
    · exact ((R U D (adjust s) x j).norm_coe_le_norm p).trans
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

def embed (s : ℝ) : Example s →ₗᵢ[ℝ] C(Ω,ℝ) :=
  { toFun := values s
    map_add' := by
      intro x y
      ext p
      rcases p with ⟨j,t⟩|i
      · change R U D (adjust s) (x+y) j t = _
        rw [map_add]
        rfl
      change Q U D (adjust s) i (x+y) = _
      rw [map_add]
      rfl
    map_smul' := by
      intro c x
      ext p
      rcases p with ⟨j,t⟩|i
      · change R U D (adjust s) (c • x) j t = _
        rw [map_smul]
        rfl
      change Q U D (adjust s) i (c • x) = _
      rw [map_smul]
      rfl
    norm_map' := values_norm s }


def edge (p : unitInterval) : Set Ω := {x | Sum.elim (fun a : J × unitInterval => a.2 ≤ p) (fun _ => True) x}

def face (s : ℝ) (p : unitInterval) := hull (embed s) (edge p)

theorem edge_nonempty (p : unitInterval) : (edge p).Nonempty := ⟨.inr 0,trivial⟩

def restrict (s : ℝ) (p : unitInterval) : Example s →L[ℝ] Input p :=
  let e : C(Iic p,unitInterval) := ⟨Subtype.val,continuous_subtype_val⟩
  let F := ContinuousLinearMap.pi (fun j : J =>
    (ContinuousMap.compCLM ℝ ℝ e).comp ((ContinuousLinearMap.proj j).comp (R U D (adjust s))))
  F.prod (ContinuousLinearMap.pi (Q U D (adjust s)))

theorem restrict_iff (s : ℝ) (p : unitInterval) (x : Example s) (y : Input p) :
    restrict s p x = y ↔ (∀ i, Q U D (adjust s) i x = y.2 i) ∧
      (∀ j, ∀ z : Iic p, R U D (adjust s) x j z = y.1 j z) := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  exact fun h => Prod.ext (funext (fun j => ContinuousMap.ext (h.2 j))) (funext h.1)

theorem restriction (s : ℝ) (p : unitInterval) :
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

theorem onto (s : ℝ) (p : unitInterval) (hp : p < 1) : Function.Surjective (restrict s p) := by
  have hp' : 0 < 1 - (p : ℝ) := sub_pos.mpr hp
  let k := max 1 (3/(1-(p:ℝ)))
  have hk : 50000/50001 + (p:ℝ) < (1-p) * k := by
    have h : 3/(1-(p:ℝ)) ≤ k := le_max_right _ _
    rw [div_le_iff₀ hp'] at h
    linarith
  obtain ⟨T,_,hT⟩ := (interpolates_iff s p hp k (le_max_left _ _)).mpr hk
  exact fun y => ⟨T y,(restrict_iff s p _ _).mpr (hT y)⟩

theorem has_unit (s : ℝ) : ∃ e : Example s, embed s e = 1 := by
  obtain ⟨e,_,he,hq⟩ := preserves_constants s
  refine ⟨e,?_⟩
  ext x
  rcases x with ⟨j,t⟩|i
  · exact he j t
  exact hq i

theorem affine_retraction (s : ℝ) (p : unitInterval) (hp : p < 1) :
    AffineRetract (embed s) (face s p) ↔ Retracts s p := by
  obtain ⟨e,he⟩ := has_unit s
  have h1 : restrict s p e = 1 := by
    apply (restrict_iff _ _ _ _).mpr
    have h (i) : embed s e i = 1 := by rw [he,ContinuousMap.one_apply]
    exact ⟨fun i => h (.inr i),fun j t => h (.inl (j,t))⟩
  rw [face,retract_iff_lift (restriction s p) (edge_nonempty _) he (onto s p hp),h1]
  constructor
  · rintro ⟨T,ht,hT,hu⟩
    refine ⟨T,ht,fun y => (restrict_iff _ _ _ _).mp (hT y),?_⟩
    intro j t
    rw [hu]
    change embed s e (.inl (j,t)) = 1
    rw [he,ContinuousMap.one_apply]
  rintro ⟨T,ht,hT,hu⟩
  refine ⟨T,ht,fun y => (restrict_iff _ _ _ _).mpr (hT y),?_⟩
  apply (embed s).injective
  rw [he]
  ext x
  rcases x with ⟨j,t⟩|i
  · exact hu j t
  exact (hT 1).1 i

theorem exposed (s : ℝ) (p : unitInterval) : IsExposed ℝ (K (embed s)) (face s p) := by
  obtain ⟨e,he⟩ := has_unit s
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
  let x := pack U D (adjust s) y G hG
  have hv (j) (t) : embed s (e-x) (.inl (j,t)) = 1-a j*(1-b t) := by
    rw [map_sub,he,ContinuousMap.sub_apply,ContinuousMap.one_apply]
    rfl
  apply hull_exposed (embed s) (edge_nonempty p) (x := e-x)
  · rintro (⟨j,t⟩|i) ht
    · rw [hv,(h₁ t).mp ht]
      ring
    rw [map_sub,he,ContinuousMap.sub_apply,ContinuousMap.one_apply]
    change 1-adjust s i (core v,core w) = 1
    rw [adjust_apply,weight_core,q_core,weight_core]
    unfold v w
    ring
  rintro (⟨j,t⟩|i) ht
  · rw [hv]
    have ha : 0 < a j := by unfold a; split <;> norm_num
    exact sub_lt_self _ (mul_pos ha (sub_pos.mpr ((h t).2.lt_of_ne (mt (h₁ t).mpr ht))))
  exact (ht trivial).elim

theorem threshold (p : unitInterval) (hp : p < 1) :
    AffineRetract (embed 0) (face 0 p) ↔ (p:ℝ) < 1/400008 :=
  (affine_retraction 0 p hp).trans (retracts_iff p hp)

theorem separates :
    ∃ p : unitInterval, 0 < p ∧ p < 1 ∧ IsExposed ℝ (K (embed 0)) (face 0 p) ∧
      (∃ T : Input p →L[ℝ] Example 0, ‖T‖ ≤ 1 ∧ ∀ y, restrict 0 p (T y) = y) ∧
      ¬ AffineRetract (embed 0) (face 0 p) := by
  obtain ⟨p,hp,hp',⟨T,ht,hT⟩,hn⟩ := separated_thresholds
  exact ⟨p,hp,hp',exposed 0 p,⟨T,ht,fun y => (restrict_iff _ _ _ _).mpr (hT y)⟩,
    mt (affine_retraction 0 p hp').mp hn⟩

#print axioms exposed
#print axioms threshold
#print axioms separates
end Threshold
end Winter.Numerical.Five
