import NumericalGraph

/-!
Transport of the full rank-one numerical range and square-zero witnesses
under real linear isometric equivalence.
-/
noncomputable section
open Set Module
namespace Winter.Numerical

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] X} {S : Y →L[ℝ] Y}

theorem intertwine_bound (L : X ≃ₗᵢ[ℝ] Y) (h : ∀ x, S (L x) = L (T x)) :
    ‖S‖ ≤ ‖T‖ ∧ radius S ≤ radius T := by
  constructor
  · apply S.opNorm_le_bound (norm_nonneg _)
    intro y
    obtain ⟨x,rfl⟩ := L.surjective y
    rw [h,L.norm_map,L.norm_map]
    exact T.le_opNorm x
  apply Real.sSup_le _ (radius_nonneg T)
  rintro _ ⟨y,f,hy,hf,hfy,rfl⟩
  obtain ⟨x,rfl⟩ := L.surjective y
  let g := f.comp L.toContinuousLinearEquiv.toContinuousLinearMap
  have hg : ‖g‖ ≤ 1 := by
    apply g.opNorm_le_bound zero_le_one
    intro x
    exact (f.le_opNorm (L x)).trans_eq (by rw [hf,L.norm_map])
  rw [h]
  rw [L.norm_map] at hy
  exact saturated_bound T hg (x:=x) ⟨hy.le,congrArg abs hfy |>.trans abs_one⟩

theorem intertwine_witness (L : X ≃ₗᵢ[ℝ] Y) (T : X →L[ℝ] X) :
    ∃ S : Y →L[ℝ] Y, (∀ x, S (L x) = L (T x)) ∧ ‖S‖ = ‖T‖ ∧ radius S = radius T ∧
      finrank ℝ (LinearMap.range S.toLinearMap) = finrank ℝ (LinearMap.range T.toLinearMap) := by
  let S := L.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp L.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have h (x) : S (L x) = L (T x) := by
    change L (T (L.symm (L x))) = _
    rw [L.symm_apply_apply]
  have h' (y) : T (L.symm y) = L.symm (S y) := by
    obtain ⟨x,rfl⟩ := L.surjective y
    rw [h,L.symm_apply_apply,L.symm_apply_apply]
  obtain ⟨hn,hv⟩ := intertwine_bound L h
  obtain ⟨hn',hv'⟩ := intertwine_bound L.symm h'
  refine ⟨S,h,le_antisymm hn hn',le_antisymm hv hv',?_⟩
  have he : LinearMap.range S.toLinearMap =
      (LinearMap.range T.toLinearMap).map L.toLinearEquiv.toLinearMap := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨x,rfl⟩ := L.surjective z
      exact ⟨_,⟨x,rfl⟩,(h x).symm⟩
    rintro ⟨z,⟨x,rfl⟩,rfl⟩
    exact ⟨_,h x⟩
  rw [he]
  exact (L.toLinearEquiv.submoduleMap (LinearMap.range T.toLinearMap)).finrank_eq.symm

theorem rank_one_transport (L : X ≃ₗᵢ[ℝ] Y) : rankOneTests X ⊆ rankOneTests Y := by
  rintro _ ⟨T,ht,hr,rfl⟩
  obtain ⟨S,_,hn,hv,hr'⟩ := intertwine_witness L T
  exact ⟨S,hn.trans ht,hr'.trans hr,hv.symm⟩

theorem rank_one_isometry (L : X ≃ₗᵢ[ℝ] Y) : rankOneIndex Y = rankOneIndex X :=
  congrArg sInf (Subset.antisymm (rank_one_transport L.symm) (rank_one_transport L))

def AttainedSquare (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (r : ℝ) : Prop :=
  ∃ T : X →L[ℝ] X, ‖T‖ = 1 ∧ finrank ℝ (LinearMap.range T.toLinearMap) = 1 ∧
    (∀ x, T (T x) = 0) ∧ radius T = r

theorem AttainedSquare.transport {r : ℝ} (w : AttainedSquare X r) (L : X ≃ₗᵢ[ℝ] Y) :
    AttainedSquare Y r := by
  obtain ⟨T,ht,hr,hz,hv⟩ := w
  obtain ⟨S,h,hn,hv',hr'⟩ := intertwine_witness L T
  refine ⟨S,hn.trans ht,hr'.trans hr,?_,hv'.trans hv⟩
  intro y
  obtain ⟨x,rfl⟩ := L.surjective y
  rw [h,h,hz,map_zero]

#print axioms rank_one_isometry
#print axioms AttainedSquare.transport
end Winter.Numerical
