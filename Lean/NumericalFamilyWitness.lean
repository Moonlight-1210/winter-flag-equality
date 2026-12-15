import NumericalFamilyPath
import NumericalAttainment

/-! The full index along the two-dimensional realization is attained by
a rank-two operator annihilated by its third power. -/
noncomputable section
open Set Module WithLp
namespace Winter.Numerical.Five.Family
set_option backward.isDefEq.respectTransparency false

variable {A t : ℝ}

private def injectAB : ℝ × ℝ →ₗ[ℝ] Y :=
  { toFun := fun z => pt z.1 z.2 0
    map_add' := by
      intro x y
      apply WithLp.ofLp_injective
      apply Prod.ext
      · rfl
      apply WithLp.ofLp_injective
      simp [pt]
    map_smul' := by
      intro c x
      apply WithLp.ofLp_injective
      apply Prod.ext
      · rfl
      apply WithLp.ofLp_injective
      simp [pt] }

private theorem rank_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (Q : Fin 5 → StrongDual ℝ E) (h : ¬ Collinear Q T)
    (g : ℝ × ℝ →ₗ[ℝ] E) (hg : ∀ x, ∃ z, g z = T x) :
    FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧
    finrank ℝ (LinearMap.range T.toLinearMap) = 2 := by
  have hm : LinearMap.range T.toLinearMap ≤ LinearMap.range g := by
    rintro _ ⟨x,rfl⟩
    exact hg x
  let hd := Submodule.finiteDimensional_of_le hm
  have hh := (Submodule.finrank_mono hm).trans g.finrank_range_le
  rw [Module.finrank_prod,Module.finrank_self] at hh
  refine ⟨hd,?_⟩
  by_contra! he
  have hl : finrank ℝ (LinearMap.range T.toLinearMap) ≤ 1 := by omega
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp hl
  apply h
  intro i _ x y
  obtain ⟨a,ha⟩ := hv ⟨T x,x,rfl⟩
  obtain ⟨b,hb⟩ := hv ⟨T y,y,rfl⟩
  have ha' : a • v.val = T x := congrArg Subtype.val ha
  have hb' : b • v.val = T y := congrArg Subtype.val hb
  rw [← ha',← hb',map_smul,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

def AttainedCube (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (r : ℝ) : Prop :=
  ∃ T : X →L[ℝ] X, ‖T‖ = 1 ∧ radius T = r ∧ (∀ x, T (T (T x)) = 0) ∧
    finrank ℝ (LinearMap.range T.toLinearMap) = 2

theorem rotated_cube (A : ℝ) (y : Y × Y) :
    rotated A (rotated A (rotated A y)) = 0 := by
  unfold rotated
  simp only [smul_apply,map_smul]
  have hz : improved (improved (improved y)) = 0 := by
    change corrected 0 (exactK*0) = 0
    simp [corrected,core,pt]
  rw [hz,smul_zero,smul_zero,smul_zero]

theorem attained_cube (hA : Range A) (ht' : t ∈ Icc (0:ℝ) 1) :
    AttainedCube (Space (line A t)) (Square.k A) := by
  let L := MeanGraph.L U D (line A t)
  let R := MeanGraph.R U D (line A t)
  let C := MeanGraph.C U D (line A t)
  let T := MeanGraph.transfer U D (line A t) (rotated A)
  have hn := MeanGraph.norming U D (line A t)
  have ht : ‖T‖ = 1 := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
      intro x hx
      have hy := (MeanGraph.norm_L_le U D (line A t) x).trans ((hn _ _).mp hx.le).1
      apply (hn _ _).mpr
      refine ⟨?_,rotated_image hA ht' _ hy⟩
      change ‖R (C ((rotated A) (L x)))‖ ≤ 1
      unfold R C
      rw [MeanGraph.R_C]
      exact (rotated_base hA _ hy).trans hA.valid.kle
    obtain ⟨y,hy,hq,j,hj⟩ := rotated_witness hA ht'
    have hcy : ‖C y‖ ≤ 1 := (hn _ _).mpr ⟨by unfold C; rwa [MeanGraph.R_C],hq⟩
    have hh := ((hn _ _).mp (T.le_opNorm (C y))).2 j
    change |line A t j ((rotated A) y)| ≤ _ at hh
    exact hj.symm.trans_le (hh.trans (mul_le_of_le_one_right (norm_nonneg _) hcy))
  have hv : radius T = index (Space (line A t)) := by
    apply le_antisymm _ (index_le T ht)
    rw [index_constant hA ht']
    apply radius_le_active hn hA.valid.kpos.le
    · intro x hx
      change ‖R (C ((rotated A) (L x)))‖ ≤ _
      unfold R C
      rw [MeanGraph.R_C]
      exact rotated_base hA _ ((MeanGraph.norm_L_le U D (line A t) x).trans ((hn _ _).mp hx).1)
    intro i x hx he
    obtain ⟨hr,hq⟩ := (hn _ _).mp hx
    exact rotated_active hA ht' i (L x) ((MeanGraph.norm_L_le U D (line A t) x).trans hr) hq he
  refine ⟨T,ht,hv.trans (index_constant hA ht'),?_,?_⟩
  · intro x
    change C (rotated A (rotated A (rotated A (L x)))) = 0
    rw [rotated_cube,map_zero]
  apply (rank_two T (MeanGraph.Q U D (line A t)) _
    ((C.comp (rotated A)).toLinearMap.comp (injectAB.prod injectAB))
    (fun x => ⟨((L x).1.fst,(L x).1.snd.fst),rfl⟩)).2
  intro hh
  let x : Y × Y := (pt 1 0 0,0)
  let y : Y × Y := (pt 0 1 0,0)
  have h := hh 1 (Or.inl rfl) (C x) (C y)
  change line A t 0 (rotated A x) * line A t 1 (rotated A y) =
    line A t 0 (rotated A y) * line A t 1 (rotated A x) at h
  rw [rotated_zero hA,rotated_zero hA,rotated_apply,signs1] at h
  simp [x,y,pt] at h
  exact hA.valid.kpos.ne' h

open States
set_option maxHeartbeats 400000

def AttainedOne (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (s : ℝ) : Prop :=
  ∃ T : X →L[ℝ] X, ‖T‖ = 1 ∧ radius T = s ∧ finrank ℝ (LinearMap.range T.toLinearMap) = 1

theorem AttainedCube.transport {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {r : ℝ} (w : AttainedCube X r)
    (L : X ≃ₗᵢ[ℝ] Z) : AttainedCube Z r := by
  obtain ⟨T,ht,hv,hz,hr⟩ := w
  obtain ⟨S,h,hn,hv',hr'⟩ := intertwine_witness L T
  refine ⟨S,hn.trans ht,hv'.trans hv,?_,hr'.trans hr⟩
  intro y
  obtain ⟨x,rfl⟩ := L.surjective y
  rw [h,h,h,hz,map_zero]

theorem AttainedOne.transport {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {r : ℝ} (w : AttainedOne X r)
    (L : X ≃ₗᵢ[ℝ] Z) : AttainedOne Z r := by
  obtain ⟨T,ht,hv,hr⟩ := w
  obtain ⟨S,_,hn,hv',hr'⟩ := intertwine_witness L T
  exact ⟨S,hn.trans ht,hv'.trans hv,hr'.trans hr⟩

theorem attainedOne_graph {q : Rows} {s : ℝ} (hs : rankOneIndex (Space q) = s) :
    AttainedOne (Space q) s := by
  obtain ⟨T,_,hr,ht,hv⟩ := MeanGraph.rank_one_index_attained U D q
  exact ⟨T,ht,hv.trans hs,hr⟩

theorem joint_attainment {q : Rows} (H : Good q) {r s : ℝ}
    (h : AttainedCube (Space q) r) (hs : rankOneIndex (Space q) = s) :
    AttainedCube (States.A (embed q)) r ∧ AttainedOne (States.A (embed q)) s := by
  obtain ⟨e,he⟩ := has_unit H
  obtain ⟨L,_⟩ := whole_equiv he
  exact ⟨h.transport L,(attainedOne_graph hs).transport L⟩

theorem rank_profile_attained {r s : ℝ} (hr : 100000/205701 ≤ r) (hr' : r ≤ 100000/205641)
    (hl : r ≤ s) (hu : s ≤ 4863/10000) :
    ∃ q : Rows, Profile q r s ∧ AttainedCube (States.A (embed q)) r ∧
      AttainedOne (States.A (embed q)) s := by
  obtain ⟨h,he⟩ := Square.inverse hr (hr'.trans (by norm_num))
  have hp : 0 < r := (by norm_num : (0:ℝ) < 100000/205701).trans_le hr
  have hA : Range (Square.param r) := by
    refine ⟨?_,h.2⟩
    rw [Square.param,le_sub_iff_add_le,← one_div,le_div_iff₀ hp]
    linarith
  obtain ⟨t,ht,hi,hs⟩ := rank_range hA (he.trans_le hl) hu
  have hC := attained_cube hA ht
  rw [he] at hC
  exact ⟨_,realization (line_good _ _) (hi.trans he) hs,joint_attainment (line_good _ _) hC hs⟩

#print axioms attained_cube
#print axioms rank_profile_attained
end Winter.Numerical.Five.Family
