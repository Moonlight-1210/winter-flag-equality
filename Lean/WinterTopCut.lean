import WinterEnvelope

/-! A partition of the opposite level respected by the zero sets of
all ridge neighbors gives an actual affine join decomposition. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F C : Finset L}

def RespectsRidges (A : Cloud L) (S F C : Finset L) : Prop :=
  ∀ r, A.Coord S r → A.Row F r →
    ∀ x ∈ S \ F, ∀ y ∈ S \ F, r x = 0 → r y = 0 → x ∈ C → y ∈ C

private theorem center_eval (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (φ : Func L →ₗ[ℝ] ℝ)
    (hz : ∀ v ∈ A.V, (∀ z ∈ S \ F, v z = 0) → φ v = 0)
    (he : ∀ r, A.Coord S r → A.Row F r → φ r = φ 1)
    (hp : 0 ≤ φ 1) {x : L} (hx : x ∈ S \ F) {u : Func L} (hu : u ∈ A.V) :
    φ u = φ 1 * u x := by
  let ψ := φ - φ 1 • atLabel x
  have e (v) : ψ v = φ v - φ 1 * v x := rfl
  have hzero (w) (hw : w ∈ A.V) (h0 : ∀ j ∈ F, w j = 0) : ψ w = 0 := by
    have hv := A.V.sub_mem hw (A.V.smul_mem (w x) A.unit)
    have hh := hz _ hv (by
      intro z h
      have hd := ht.equal_diff hf (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp h).2
        (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2 hw A.V.zero_mem h0
      simp at hd
      simp [hd])
    rw [map_sub,map_smul,smul_eq_mul] at hh
    rw [e,mul_comm]
    exact hh
  have hψ : ψ 1 = 0 := by rw [e,Pi.one_apply,mul_one,sub_self]
  have hrow (r) (hr : A.Row F r) : 0 ≤ ψ r := by
    obtain ⟨hr,T,hT,h0,h1⟩ := hr
    obtain ⟨w,hw,hw0,hw1,hbin⟩ := ht.lift hf.1 hT
    have he' : ψ (r-w) = 0 := hzero _ (A.V.sub_mem hr hw) (by
      intro j hj
      rw [Pi.sub_apply]
      by_cases h : j ∈ T
      · rw [h0 _ h,hw0 _ h,sub_self]
      rw [h1 _ hj h,hw1 _ hj h,sub_self])
    rw [map_sub] at he'
    rw [sub_eq_zero.mp he',e,he w ⟨hw,hbin⟩ ⟨hw,T,hT,hw0,hw1⟩]
    rcases hbin x (Finset.mem_sdiff.mp hx).1 with h|h <;> simp [h,hp]
  have nonneg (v) (hv : v ∈ A.V) : 0 ≤ ψ v := by
    obtain ⟨j,hj,hmin⟩ := F.exists_min_image v hf.1.2.1
    have hn := (ht.face hf.1).row_positive ψ hzero hψ.ge hrow _
      (A.V.sub_mem hv (A.V.smul_mem (v j) A.unit))
      (fun i hi => by simp [hmin i hi])
    simpa [hψ] using hn
  have h₁ := nonneg u hu
  have h₂ := nonneg _ (A.V.neg_mem hu)
  rw [map_neg] at h₂
  exact sub_eq_zero.mp (le_antisymm (neg_nonneg.mp h₂) h₁)

theorem RespectsRidges.cut (h : A.RespectsRidges S F C) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) {x y : L} (hx : x ∈ S \ F) (hy : y ∈ S \ F)
    {v : Func L} (hv : v ∈ A.V) (hxy : v x ≠ v y) : A.Cut C (S \ F) := by
  intro u hu
  let H := S \ F
  let mask : Func L →ₗ[ℝ] (H → ℝ) :=
    LinearMap.pi fun i => if i.val ∈ C then atLabel i.val else 0
  have em (f : Func L) (i : H) : mask f i = if i.val ∈ C then f i else 0 := by
    simp only [mask,LinearMap.pi_apply]
    split <;> rfl
  suffices mask u ∈ A.Space H by
    obtain ⟨w,hw⟩ := this
    exact ⟨w.val,w.property,fun z hz => (congrFun hw ⟨z,hz⟩).trans (em u ⟨z,hz⟩)⟩
  by_contra hn
  obtain ⟨f,hf',hker⟩ := Submodule.exists_le_ker_of_notMem hn
  let φ := f.comp mask
  have hz (w) (_hw : w ∈ A.V) (h0 : ∀ z ∈ S \ F, w z = 0) : φ w = 0 := by
    have e : mask w = 0 := funext fun i => by simp [em,h0 _ i.property]
    rw [show φ w = f (mask w) from rfl,e,map_zero]
  have he (r) (hr : A.Coord S r) (hR : A.Row F r) : φ r = φ 1 := by
    have hm : mask (1-r) ∈ A.Space H := by
      by_cases ex : ∃ x ∈ H, r x = 0 ∧ x ∈ C
      · obtain ⟨a,ha,ha0,hac⟩ := ex
        refine ⟨⟨1-r,A.V.sub_mem A.unit hr.1⟩,?_⟩
        ext i
        rw [em]
        change (1:ℝ) - r i = if i.val ∈ C then 1 - r i else 0
        rcases hr.2 i (Finset.mem_sdiff.mp i.property).1 with hi|hi
        · rw [if_pos (h r hr hR a ha i i.property ha0 hi hac)]
        simp [hi]
      have e : mask (1-r) = 0 := by
        ext i
        rw [em]
        by_cases hi : i.val ∈ C
        · have hi1 := (hr.2 i (Finset.mem_sdiff.mp i.property).1).resolve_left
            (fun hi0 => ex ⟨i,i.property,hi0,hi⟩)
          simp [hi,hi1]
        simp [hi]
      rw [e]
      exact (A.Space H).zero_mem
    have he : φ (1-r) = 0 := hker hm
    rwa [map_sub,sub_eq_zero,eq_comm] at he
  have eval (z) (hz' : z ∈ S \ F) (w) (hw : w ∈ A.V) : φ w = φ 1 * w z := by
    rcases le_total 0 (φ 1) with hp|hp
    · exact center_eval ht hf φ hz he hp hz' hw
    have h' := center_eval ht hf (-φ)
      (fun w hw e => by simp [hz w hw e]) (fun r hr hR => by simp [he r hr hR])
      (by simpa using hp) hz' hw
    simpa using h'
  have h0 : φ 1 = 0 := by
    by_contra hn
    exact hxy (mul_left_cancel₀ hn ((eval x hx v hv).symm.trans (eval y hy v hv)))
  exact hf' ((eval x hx u hu).trans (by rw [h0,zero_mul]))

#print axioms RespectsRidges.cut
end Winter.Cloud
