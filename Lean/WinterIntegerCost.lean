import WinterFirstLinear

/-! Integrality of the difference functional on binary effects of
any facet of a two-level polytope. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F : Finset L} {x y : L}

theorem TwoLevel.delta_integer (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F) {u : Func L}
    (hu : u ∈ A.V) (hb : ∀ z ∈ F, u z = 0 ∨ u z = 1) :
    ∃ k : ℤ, u x - u y = k := by
  have hc (c : ℝ) (he : ∀ i ∈ F, u i = c) : ∃ k : ℤ, u x - u y = k := by
    have e := ht.equal_diff hf (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
      (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2 hu (A.V.smul_mem c A.unit)
      (fun i hi => by simp [he i hi])
    exact ⟨0,by simpa using e⟩
  have hs := hf.1
  by_cases hz : ∃ i ∈ F, u i = 0
  case neg => exact hc 1 (fun j hj => (hb j hj).resolve_left (fun e => hz ⟨j,hj,e⟩))
  by_cases ho : ∃ i ∈ F, u i = 1
  case neg => exact hc 0 (fun j hj => (hb j hj).resolve_right (fun e => ho ⟨j,hj,e⟩))
  obtain ⟨r,hr,hru,i,hi,hi1⟩ := ht.peel hs hu hb hz ho
  let v := u - r
  have hv : v ∈ A.V := A.V.sub_mem hu hr.1
  have hvb (z) (hz : z ∈ F) : v z = 0 ∨ v z = 1 := by
    change u z - r z = 0 ∨ u z - r z = 1
    rcases hb z hz with h'|h' <;> rcases hr.binary z (hs.1 hz) with e|e <;>
      first | left; linarith [hru z hz] | right; linarith [hru z hz]
  have hsmall : F.filter (fun z => v z = 1) ⊂ F.filter (fun z => u z = 1) := by
    constructor
    · intro z hz
      obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
      change u z - r z = 1 at he
      exact Finset.mem_filter.mpr ⟨hz,(hb z hz).resolve_left
        (by linarith [(hr.effect z (hs.1 hz)).1])⟩
    intro hh
    have hi' := (hb i hi).resolve_left (by linarith [hru i hi])
    have hh' : u i - r i = 1 := (Finset.mem_filter.mp (hh (Finset.mem_filter.mpr ⟨hi,hi'⟩))).2
    linarith

  obtain ⟨k,hk⟩ := TwoLevel.delta_integer ht hf hx hy hv hvb
  simp only [v,Pi.sub_apply] at hk
  rcases hr.binary x (Finset.mem_sdiff.mp hx).1 with ex|ex <;>
    rcases hr.binary y (Finset.mem_sdiff.mp hy).1 with ey|ey
  · exact ⟨k,by linarith⟩
  · exact ⟨k-1,by push_cast;linarith⟩
  · exact ⟨k+1,by push_cast;linarith⟩
  · exact ⟨k,by linarith⟩
termination_by (F.filter fun z => u z = 1).card
decreasing_by exact Finset.card_lt_card hsmall

theorem TwoLevel.delta_binary_bound (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F)
    {u : Func L} (hu : u ∈ A.V) (hb : ∀ z ∈ F, u z = 0 ∨ u z = 1) :
    u x - u y ≤ (⌊‖A.probe F x - A.probe F y‖ / 2⌋₊ : ℝ) := by
  let g := A.probe F x - A.probe F y
  have hv := A.V.sub_mem (A.V.add_mem hu hu) A.unit
  have h1 : ‖A.rep F _ hv‖ ≤ 1 := by
    change ‖(A.rep F _ hv).val‖ ≤ 1
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    change ‖u j + u j - 1‖ ≤ 1
    rcases hb j j.property with e|e <;> norm_num [e]
  have hl := (le_abs_self _).trans ((g.le_opNorm (A.rep F _ hv)).trans
    (mul_le_of_le_one_right (norm_nonneg g) h1))
  unfold g at hl
  rw [ht.delta hf hx hy hv] at hl
  simp only [Pi.sub_apply,Pi.add_apply,Pi.one_apply] at hl
  obtain ⟨k,hk⟩ := ht.delta_integer hf hx hy hu hb
  by_cases hn : 0 ≤ k
  · have he : u x - u y = (k.toNat : ℝ) := by rw [hk,← Int.cast_natCast,Int.toNat_of_nonneg hn]
    rw [he]
    exact_mod_cast (Nat.le_floor (show (k.toNat : ℝ) ≤ ‖A.probe F x - A.probe F y‖ / 2 by
      linarith))
  have hk0 : (k : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hn
  exact le_trans (by linarith : u x - u y ≤ 0) (Nat.cast_nonneg _)

theorem TwoLevel.delta_norm (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F)
    (hc : ∀ u ∈ A.V, Effect F u →
      u ∈ convexHull ℝ {v | v ∈ A.V ∧ ∀ z ∈ F, v z = 0 ∨ v z = 1}) :
    ‖A.probe F x - A.probe F y‖ = 2 * (⌊‖A.probe F x - A.probe F y‖ / 2⌋₊ : ℝ) := by
  let d := ‖A.probe F x - A.probe F y‖
  let n := (⌊d / 2⌋₊ : ℝ)
  have ha (u) (hu : u ∈ A.V) (he : Effect F u) : u x - u y ≤ n := by
    let l := atLabel x - atLabel y
    change u ∈ {v | l v ≤ n}
    apply convexHull_min _ (convex_halfSpace_le l.isLinear n) (hc u hu he)
    rintro v ⟨hv,hb⟩
    exact ht.delta_binary_bound hf hx hy hv hb
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
    intro v hn
    obtain ⟨u,hu,rfl⟩ := has_rep v
    have hw (i) (hi : i ∈ F) : |u i| ≤ 1 := by
      rw [← Real.norm_eq_abs,← hn]
      exact norm_le_pi_norm (A.rep F u hu).val ⟨i,hi⟩
    have hp := ha _ (A.V.smul_mem (1/2:ℝ) (A.V.add_mem A.unit hu)) (by
      intro i hi
      simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.one_apply]
      constructor <;> linarith [abs_le.mp (hw i hi)])
    have hm := ha _ (A.V.smul_mem (1/2:ℝ) (A.V.sub_mem A.unit hu)) (by
      intro i hi
      simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.one_apply]
      constructor <;> linarith [abs_le.mp (hw i hi)])
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,Pi.one_apply] at hp hm
    rw [ht.delta hf hx hy hu,Real.norm_eq_abs,abs_le]
    change -(2 * n) ≤ _ ∧ _ ≤ 2 * n
    constructor <;> linarith
  change 2 * n ≤ d
  have hn : n ≤ d / 2 := Nat.floor_le (by unfold d; positivity)
  linarith

#print axioms TwoLevel.delta_integer
#print axioms TwoLevel.delta_norm
end Winter.Cloud
