import NumericalMeanPath

/-!
The common boundary as one compact space Ω. All examples are actual
closed unital subspaces of C(Ω,ℝ), with the index of the inherited
norm. At index 1 we use the full continuous-function space.
-/
noncomputable section
open Set
namespace Winter.Numerical
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem index_equiv [Nontrivial X] (e : X ≃ₗᵢ[ℝ] Y) : index Y = index X := by
  have hn : Nontrivial Y := e.symm.surjective.nontrivial
  by_contra h
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  let c := |index Y - index X|/3
  have hc : 0 < c := by unfold c; positivity
  have hf (x : X) : ‖e x‖ ≤ 1 * ‖x‖ := by rw [e.norm_map,one_mul]
  have hg (y : Y) : ‖e.symm y‖ ≤ 1 * ‖y‖ := by rw [e.symm.norm_map,one_mul]
  have he := index_distortion e.toContinuousLinearEquiv.toContinuousLinearMap
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap e.symm_apply_apply e.apply_symm_apply
    zero_le_one zero_le_one (by norm_num) hf hg hc
  unfold distortion c at he
  norm_num at he
  linarith

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]

/-- The specified function values are interpolated in the inherited
closed unit ball with strict inequality at every other point. -/
def FiniteInterpolation (E : Submodule ℝ C(M,ℝ)) : Prop :=
  ∀ s : Set M, s.Finite → ∀ f : s → ℝ, (∀ x, |f x| ≤ 1) →
    ∃ u ∈ E, ‖u‖ ≤ 1 ∧ (∀ x : s, u x = f x) ∧ ∀ x ∉ s, |u x| < 1

theorem full_interpolation [T2Space M] [FirstCountableTopology M] :
    FiniteInterpolation (⊤ : Submodule ℝ C(M,ℝ)) := by
  intro s hs f hf
  have hi : Finite s := hs.to_subtype
  let F : C(s,ℝ) := ⟨f,continuous_of_discreteTopology⟩
  obtain ⟨a,ha,he⟩ := F.exists_restrict_eq_forall_mem_of_closed
    (t := Icc (-1:ℝ) 1) (fun x => abs_le.mp (hf x)) ⟨0,by norm_num⟩ hs.isClosed
  obtain ⟨b,hb,_,_,hv⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ
    hs.isCompact hs.isGδ isClosed_empty (disjoint_empty s)
  have hm (x : M) : |(b*a) x| ≤ b x := by
    rw [ContinuousMap.mul_apply,abs_mul,abs_of_nonneg (hv x).1]
    exact mul_le_of_le_one_right (hv x).1 (abs_le.mpr (ha x))
  have hh (x : M) : x ∈ s ↔ b x = 1 := by rw [hb]; rfl
  refine ⟨b*a,Submodule.mem_top,?_,?_,?_⟩
  · rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    rw [Real.norm_eq_abs]
    exact (hm x).trans (hv x).2
  · intro x
    rw [ContinuousMap.mul_apply,(hh _).mp x.property,one_mul]
    exact congrArg (fun g : C(s,ℝ) => g x) he
  intro x hx
  exact (hm x).trans_lt ((hv x).2.lt_of_ne (mt (hh x).mpr hx))

theorem full_index [Nonempty M] : index (⊤ : Submodule ℝ C(M,ℝ)) = 1 := by
  let e : C(M,ℝ) →ₗᵢ[ℝ] C(M,ℝ) := LinearIsometry.id
  have he : e.range = ⊤ := LinearMap.range_eq_top.mpr (fun x => ⟨x,rfl⟩)
  rw [← he,index_equiv e.equivRange]
  apply le_antisymm index_le_one
  apply lower_index
  intro T hT
  rw [← hT]
  let R := ContinuousLinearMap.id ℝ C(M,ℝ)
  let Q : C(M,ℝ) →L[ℝ] ℝ := 0
  have hn (x : C(M,ℝ)) : ‖x‖ = max ‖R x‖ ‖Q x‖ := by simp [R,Q]
  have hp : SmallPeaks Q := by
    intro p δ hδ
    exact ⟨1,rfl,fun _ => by simp,fun _ _ => by simpa [Q] using hδ.le⟩
  exact base_estimate hn (fun x => ⟨x,rfl⟩) (fun _ => rfl) hp T

namespace Five
open MeanGraph

abbrev Ω := J × unitInterval ⊕ Fin 5

def evaluate (s : ℝ) (x : Curve s) : C(Ω,ℝ) :=
  ⟨Sum.elim (fun p : J × unitInterval => R U D (path s) x p.1 p.2)
    (fun i => Q U D (path s) i x),
    continuous_sumElim.mpr ⟨((show Continuous (R U D (path s) x) from
      continuous_of_discreteTopology).comp continuous_fst).eval continuous_snd,
      continuous_of_discreteTopology⟩⟩

theorem evaluate_norm (s : ℝ) (x : Curve s) : ‖evaluate s x‖ = ‖x‖ := by
  have h := norming U D (path s) x
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    obtain ⟨hr,hq⟩ := (h _).mp le_rfl
    rintro (⟨j,p⟩|i)
    · exact ((R U D (path s) x j).norm_coe_le_norm p).trans
        ((norm_le_pi_norm _ j).trans hr)
    rw [Real.norm_eq_abs]
    exact hq i
  apply (h _).mpr
  constructor
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    exact fun p => (evaluate s x).norm_coe_le_norm (.inl (j,p))
  intro i
  rw [← Real.norm_eq_abs]
  exact (evaluate s x).norm_coe_le_norm (.inr i)

def inclusion (s : ℝ) : Curve s →ₗᵢ[ℝ] C(Ω,ℝ) :=
  { toFun := evaluate s
    map_add' := by
      intro x y
      ext p
      rcases p with ⟨j,t⟩|i
      · change R U D (path s) (x+y) j t = _
        rw [map_add]
        rfl
      change Q U D (path s) i (x+y) = _
      rw [map_add]
      rfl
    map_smul' := by
      intro c x
      ext p
      rcases p with ⟨j,t⟩|i
      · change R U D (path s) (c • x) j t = _
        rw [map_smul]
        rfl
      change Q U D (path s) i (c • x) = _
      rw [map_smul]
      rfl
    norm_map' := evaluate_norm s }

def system (s : ℝ) : Submodule ℝ C(Ω,ℝ) := (inclusion s).range

theorem system_closed (s : ℝ) : IsClosed (system s : Set C(Ω,ℝ)) :=
  (inclusion s).isometry.isClosedEmbedding.isClosed_range

theorem system_unit (s : ℝ) : (1:C(Ω,ℝ)) ∈ system s := by
  obtain ⟨u,_,h₁,h₂⟩ := path_unital s
  refine ⟨u,?_⟩
  ext p
  rcases p with ⟨j,t⟩|i
  · exact h₁ j t
  exact h₂ i

theorem system_interpolates {s : ℝ} (hs : 0 < s) : FiniteInterpolation (system s) := by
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
  obtain ⟨x,hx,hq,h₁,h₂⟩ := strict U D _ (path_cube hs)
    (fun i => g (.inr i)) (fun i => hg _) B hB
    (fun j t => g (.inl (j,t))) (fun j t => hg _)
  refine ⟨inclusion s x,⟨x,rfl⟩,by rwa [(inclusion s).norm_map],?_,?_⟩
  · rintro ⟨p,hp⟩
    have h : g p = f ⟨p,hp⟩ := dif_pos hp
    rcases p with ⟨j,t⟩|i
    · exact (h₁ j ⟨t,hp⟩).trans h
    exact (hq i).trans h
  rintro (⟨j,t⟩|i) hp
  · exact h₂ j t hp
  change |Q U D (path s) i x| < 1
  rw [hq,show g (.inr i) = 0 from dif_neg hp]
  norm_num

theorem system_index (s : ℝ) : index (system s) = index (Curve s) :=
  index_equiv (inclusion s).equivRange

/-- One common compact space for every index in the closed interval.
Only the closed unital subspace varies. -/
theorem common_boundary {r : ℝ} (hl : 28/59 ≤ r) (hr : r ≤ 1) :
    ∃ E : Submodule ℝ C(Ω,ℝ), IsClosed (E : Set C(Ω,ℝ)) ∧ (1:C(Ω,ℝ)) ∈ E ∧
      FiniteInterpolation E ∧ index E = r := by
  rcases hr.eq_or_lt with h|h
  · exact ⟨⊤,by simp,Submodule.mem_top,full_interpolation,full_index.trans h.symm⟩
  obtain ⟨s,hs,_,_,he⟩ := continuum hl h
  exact ⟨system s,system_closed s,system_unit s,system_interpolates hs.1,(system_index s).trans he⟩

#print axioms index_equiv
#print axioms full_index
#print axioms system_interpolates
#print axioms common_boundary
end Five
end Winter.Numerical
