import NumericalTwoMean
import NumericalFiniteRetracts

/-!
Common extreme boundary and affine realization of the two-row interval.
-/
noncomputable section
open Set
namespace Winter.Numerical.TwoRows
open MeanGraph States
set_option backward.isDefEq.respectTransparency false

abbrev Ω := J × unitInterval ⊕ Fin 2

variable (δ : ℝ)

def evaluate (s : ℝ) (x : Curve δ s) : C(Ω,ℝ) :=
  ⟨Sum.elim (fun p : J × unitInterval => R U D (path δ s) x p.1 p.2)
    (fun i => Q U D (path δ s) i x),
    continuous_sumElim.mpr ⟨((show Continuous (R U D (path δ s) x) from
      continuous_of_discreteTopology).comp continuous_fst).eval continuous_snd,
      continuous_of_discreteTopology⟩⟩

theorem evaluate_norm (s : ℝ) (x : Curve δ s) : ‖evaluate δ s x‖ = ‖x‖ := by
  have h := norming U D (path δ s) x
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    obtain ⟨hr,hq⟩ := (h _).mp le_rfl
    rintro (⟨j,p⟩|i)
    · exact ((R U D (path δ s) x j).norm_coe_le_norm p).trans
        ((norm_le_pi_norm _ j).trans hr)
    rw [Real.norm_eq_abs]
    exact hq i
  apply (h _).mpr
  constructor
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    exact fun p => (evaluate δ s x).norm_coe_le_norm (.inl (j,p))
  intro i
  rw [← Real.norm_eq_abs]
  exact (evaluate δ s x).norm_coe_le_norm (.inr i)

def inclusion (s : ℝ) : Curve δ s →ₗᵢ[ℝ] C(Ω,ℝ) :=
  { toFun := evaluate δ s
    map_add' := by
      intro x y
      ext p
      rcases p with ⟨j,t⟩|i
      · change R U D (path δ s) (x+y) j t = _
        rw [map_add]
        rfl
      change Q U D (path δ s) i (x+y) = _
      rw [map_add]
      rfl
    map_smul' := by
      intro c x
      ext p
      rcases p with ⟨j,t⟩|i
      · change R U D (path δ s) (c • x) j t = _
        rw [map_smul]
        rfl
      change Q U D (path δ s) i (c • x) = _
      rw [map_smul]
      rfl
    norm_map' := evaluate_norm δ s }

def system (s : ℝ) : Submodule ℝ C(Ω,ℝ) := (inclusion δ s).range

theorem system_closed (s : ℝ) : IsClosed (system δ s : Set C(Ω,ℝ)) :=
  (inclusion δ s).isometry.isClosedEmbedding.isClosed_range

theorem system_unit (s : ℝ) : (1:C(Ω,ℝ)) ∈ system δ s := by
  obtain ⟨u,_,h₁,h₂⟩ := path_unital δ s
  refine ⟨u,?_⟩
  ext p
  rcases p with ⟨j,t⟩|i
  · exact h₁ j t
  exact h₂ i

theorem system_interpolates (hδ : 0 < δ) {s : ℝ} (hs : 0 < s) : FiniteInterpolation (system δ s) := by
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
  obtain ⟨x,hx,hq,h₁,h₂⟩ := strict U D _ (path_cube δ hδ hs)
    (fun i => g (.inr i)) (fun i => hg _) B hB
    (fun j t => g (.inl (j,t))) (fun j t => hg _)
  refine ⟨inclusion δ s x,⟨x,rfl⟩,by rwa [(inclusion δ s).norm_map],?_,?_⟩
  · rintro ⟨p,hp⟩
    have h : g p = f ⟨p,hp⟩ := dif_pos hp
    rcases p with ⟨j,t⟩|i
    · exact (h₁ j ⟨t,hp⟩).trans h
    exact (hq i).trans h
  rintro (⟨j,t⟩|i) hp
  · exact h₂ j t hp
  change |Q U D (path δ s) i x| < 1
  rw [hq,show g (.inr i) = 0 from dif_neg hp]
  norm_num

theorem system_index (s : ℝ) : index (system δ s) = index (Curve δ s) :=
  index_equiv (inclusion δ s).equivRange

private theorem positive_means {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (r : Fin 2 → I) (q : Fin 2 → StrongDual ℝ (Y × Y)) {δ : ℝ} (hδ : 0 < δ)
    (hq : ∀ i v w, q i (core v,core w) = (1+δ)*v i - δ*w i) :
    ∃ y : I → Y × Y, (∀ j a, 0 < D (y a) j) ∧ (∀ j, ∑ a, D (y a) j = 1) ∧
      ∀ a i, q i (y a) = if a = r i then 1 else 0 := by
  let b := (Fintype.card I : ℝ)⁻¹
  have hb : 0 < b := by unfold b; positivity
  let v (a : I) (i : Fin 2) : ℝ := if a = r i then 1 else 0
  let w (a : I) (i : Fin 2) := (v a i + δ*b)/(1+δ)
  let y (a : I) := (core (w a),core (fun _ => b))
  have hD (a : I) (j : J) : D (y a) j = if j.1 then w a j.2.2.2.2 else b := by
    exact D_pair _ _ _
  have hb' : ∑ _a : I, b = 1 := by
    simp [b,Fintype.card_ne_zero]
  refine ⟨y,?_,?_,?_⟩
  · intro j a
    rw [hD]
    split
    · unfold w v
      split <;> positivity
    exact hb
  · intro j
    simp only [hD]
    by_cases h : j.1 = true
    · simp only [h,if_true,w,← Finset.sum_div,Finset.sum_add_distrib,
        ← Finset.mul_sum,hb',mul_one]
      have h' (i) : ∑ a, v a i = 1 := by simp [v]
      rw [h',div_self (by positivity)]
    simp only [h,Bool.false_eq_true,if_false,hb']
  intro a i
  change q i (core (w a),core (fun _ => b)) = v a i
  rw [hq]
  unfold w
  rw [mul_div_cancel₀ _ (by positivity),add_sub_cancel_right]

theorem graph_retract {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (q : Fin 2 → StrongDual ℝ (Y × Y))
    (E : X →ₗᵢ[ℝ] C(Ω,ℝ)) (L : MeanGraph U D q → X)
    (hL : ∀ x j t, E (L x) (.inl (j,t)) = R U D q x j t)
    (hR : ∀ x i, E (L x) (.inr i) = Q U D q i x)
    {δ : ℝ} (hδ : 0 < δ) (hq : ∀ i v w, q i (core v,core w) = (1+δ)*v i - δ*w i)
    {S : Set Ω} (hf : S.Finite) (hs : S.Nonempty) :
    AffineRetract E (convexHull ℝ (point E '' S)) := by
  classical
  let _ := hf.fintype
  let _ : DecidableEq S := Classical.typeDecidableEq _
  have : Nonempty S := hs.to_subtype
  let r (x : Ω) : S := if h : x ∈ S then ⟨x,h⟩ else ⟨hs.choose,hs.choose_spec⟩
  have hr (x : S) : r x = x := by simp [r,x.property]
  obtain ⟨y,h₀,h₁,hy⟩ := positive_means (fun i => r (.inr i)) q hδ hq
  let A (j : J) := {t : unitInterval | (Sum.inl (j,t) : Ω) ∈ S}
  have hA (j : J) : (A j).Finite := by
    apply hf.preimage (f := fun t : unitInterval => Sum.inl (j,t))
    intro x _ z _ he
    exact congrArg Prod.snd (Sum.inl.inj he)
  have h (j) := prescribed_partition U (hA j) (fun t => r (.inl (j,t)))
    (fun a => D (y a) j) (h₀ j) (h₁ j)
  choose w hw₀ hw₁ hm hw using h
  let B (a : S) := pack U D q (y a) (fun j => w j a) (fun j => hm j a)
  have hB (a : S) (j t) : E (L (B a)) (.inl (j,t)) = w j a t := hL _ _ _
  have hB' (a : S) (i) : E (L (B a)) (.inr i) = if a = r (.inr i) then 1 else 0 :=
    (hR _ _).trans (hy a i)
  apply weighted_retract E hs (fun a => L (B a))
  · rintro a (⟨j,t⟩|i)
    · rw [hB]
      exact hw₀ j a t
    rw [hB']
    split <;> norm_num
  · rintro (⟨j,t⟩|i)
    · simp only [hB]
      exact hw₁ j t
    simp [hB']
  intro a b
  have h := hr b
  suffices E (L (B a)) b = if a = r b then 1 else 0 by rwa [h] at this
  rcases b with ⟨(⟨j,t⟩|i),hb⟩
  · exact (hB a j t).trans (hw j a t hb)
  exact hB' a i

#print axioms graph_retract

/-- Every nonempty finite-dimensional face, without a prior closedness
assumption, admits a continuous affine retraction. -/
def FiniteRetracts {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : X →ₗᵢ[ℝ] C(Ω,ℝ)) : Prop :=
  ∀ F : Set (WeakDual ℝ X), F.Nonempty → FiniteFace E F → AffineRetract E F

private theorem of_generators {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : X →ₗᵢ[ℝ] C(Ω,ℝ)} {r : ℝ} (h : Realizes E r)
    (H : ∀ S : Set Ω, S.Finite → S.Nonempty →
      AffineRetract E (convexHull ℝ (point E '' S))) : FiniteRetracts E := by
  intro F hF hf
  obtain ⟨S,hs,rfl⟩ := (h.classification F).mp hf
  apply H S hs
  by_contra! he
  rw [he,image_empty,convexHull_empty] at hF
  exact not_nonempty_empty hF

theorem curve_retracts (hδ : 0 < δ) {s : ℝ} (hs : 0 < s) : FiniteRetracts (system δ s).subtypeₗᵢ := by
  apply of_generators (subspace_realized (system_closed δ s) (system_unit δ s) (system_interpolates δ hδ hs))
  intro S hf hS
  refine graph_retract (path δ s) _ (inclusion δ s).equivRange (fun _ _ _ => rfl)
    (fun _ _ => rfl) (δ := s*δ) (by positivity) ?_ hf hS
  intro i v w
  rw [path_apply,q_core,weight_core,weight_core]
  ring

theorem full_retracts : FiniteRetracts (⊤ : Submodule ℝ C(Ω,ℝ)).subtypeₗᵢ := by
  apply of_generators (subspace_realized (E := ⊤) (by simp) Submodule.mem_top full_interpolation)
  intro S hf hS
  refine graph_retract (path 1 1) _ (fun x => ⟨inclusion 1 1 x,Submodule.mem_top⟩)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (δ := 1) (by norm_num) ?_ hf hS
  intro i v w
  rw [path_apply,q_core,weight_core,weight_core]
  ring

theorem realization_with_retractions {r : ℝ} (hl : 2000000/4233679 < r) (hr : r ≤ 1) :
    ∃ E : Submodule ℝ C(Ω,ℝ), IsClosed (E : Set C(Ω,ℝ)) ∧ (1:C(Ω,ℝ)) ∈ E ∧
      FiniteInterpolation E ∧ Realizes E.subtypeₗᵢ r ∧ FiniteRetracts E.subtypeₗᵢ := by
  have h : ∃ E : Submodule ℝ C(Ω,ℝ), IsClosed (E : Set C(Ω,ℝ)) ∧ (1:C(Ω,ℝ)) ∈ E ∧
      FiniteInterpolation E ∧ index E = r ∧ FiniteRetracts E.subtypeₗᵢ := by
    rcases hr.eq_or_lt with h|h
    · exact ⟨⊤,by simp,Submodule.mem_top,full_interpolation,full_index.trans h.symm,full_retracts⟩
    obtain ⟨δ,hδ,s,hs,he⟩ := continuum hl h
    exact ⟨system δ s,system_closed δ s,system_unit δ s,system_interpolates δ hδ hs.1,
      (system_index δ s).trans he,curve_retracts δ hδ hs.1⟩
  obtain ⟨E,hc,hu,hi,he,ht⟩ := h
  exact ⟨E,hc,hu,hi,he ▸ subspace_realized hc hu hi,ht⟩


#print axioms curve_retracts
#print axioms full_retracts
#print axioms realization_with_retractions
end Winter.Numerical.TwoRows
