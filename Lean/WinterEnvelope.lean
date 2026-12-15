import WinterRidgeLoss
import WinterBinary
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! A common upper bound for the evaluations at an obstructing
pair is a common upper bound for the entire opposite layer. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F : Finset L} {x y z : L}
theorem TwoLevel.row_positive (ht : A.TwoLevel S) (φ : Func L →ₗ[ℝ] ℝ)
    (hz : ∀ u ∈ A.V, (∀ i ∈ S, u i = 0) → φ u = 0)
    (h1 : 0 ≤ φ 1) (hb : ∀ u, A.Row S u → 0 ≤ φ u)
    (u : Func L) (hu : u ∈ A.V) (hp : ∀ i ∈ S, 0 ≤ u i) : 0 ≤ φ u := by
  by_cases hall : ∀ i ∈ S, u i = 0
  · exact (hz u hu hall).ge
  push Not at hall
  obtain ⟨i,hi,hn⟩ := hall
  obtain ⟨r,hr,hφ,hs,hr1⟩ : ∃ r, A.Coord S r ∧ 0 ≤ φ r ∧ (∀ z ∈ S, u z = 0 → r z = 0) ∧
      ∃ z ∈ S, r z = 1 := by
    by_cases ex : ∃ z ∈ S, u z = 0
    · obtain ⟨z,hz',he⟩ := ex
      have hx := A.zeros hu hp hz' he
      obtain ⟨G,hg,hsub⟩ := A.over hx ⟨hx.1,fun h => hn (Finset.mem_filter.mp (h hi)).2⟩
      obtain ⟨r,hr,h0,h1⟩ := ht hg
      obtain ⟨j,hj⟩ := Finset.sdiff_nonempty.mpr hg.2.1.2
      obtain ⟨hj,hj'⟩ := Finset.mem_sdiff.mp hj
      exact ⟨r,⟨hr,fun k hk => if h : k ∈ G then Or.inl (h0 k h) else Or.inr (h1 k hk h)⟩,hb _ ⟨hr,G,hg,h0,h1⟩,
        fun k hk he => h0 _ (hsub (Finset.mem_filter.mpr ⟨hk,he⟩)),j,hj,h1 j hj hj'⟩
    exact ⟨1,⟨A.unit,fun _ _ => Or.inr rfl⟩,h1,fun j hj he => (ex ⟨j,hj,he⟩).elim,i,hi,rfl⟩
  obtain ⟨k,hk,hmin⟩ := (S.filter fun j => r j = 1).exists_min_image u
    (Finset.filter_nonempty_iff.mpr hr1)
  obtain ⟨hk,hk'⟩ := Finset.mem_filter.mp hk
  let v := u - u k • r
  have hv := A.V.sub_mem hu (A.V.smul_mem (u k) hr.1)
  have hvp (j) (hj : j ∈ S) : 0 ≤ v j := by
    rcases hr.2 j hj with e | e
    · simpa [v,e] using hp j hj
    simpa [v,e] using hmin j (Finset.mem_filter.mpr ⟨hj,e⟩)
  have hsmall : S.filter (fun j => v j ≠ 0) ⊂ S.filter (fun j => u j ≠ 0) := by
    constructor
    · intro j hj
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hj,fun e => hj' (by simp [v,e,hs j hj e])⟩
    intro he
    have hn' : u k ≠ 0 := fun e => one_ne_zero (hk'.symm.trans (hs k hk e))
    exact (Finset.mem_filter.mp (he (Finset.mem_filter.mpr ⟨hk,hn'⟩))).2 (by simp [v,hk'])
  have ih := TwoLevel.row_positive ht φ hz h1 hb v hv hvp
  unfold v at ih
  rw [map_sub,map_smul,smul_eq_mul] at ih
  exact (mul_nonneg (hp k hk) hφ).trans (sub_nonneg.mp ih)
termination_by (S.filter fun j => u j ≠ 0).card
decreasing_by exact Finset.card_lt_card hsmall


theorem FirstLoss.envelope (h : A.FirstLoss S F) (ht : A.TwoLevel A.P)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F) (hz : z ∈ S \ F)
    {u : Func L} (hu : u ∈ A.V) (hb : ∀ j ∈ F, u j = 0 ∨ u j = 1)
    (hd : 1 < u x - u y)
    (p : (F → ℝ) →ₗ[ℝ] ℝ)
    (hp : ∀ f : F → ℝ, (∀ i, 0 ≤ f i) → 0 ≤ p f)
    (hdp : ∀ v ∈ A.V, (∀ j ∈ F, 0 ≤ v j) → v x - v y ≤ p (fun i : F => v i))
    {v : Func L} (hv : v ∈ A.V) (hv0 : ∀ j ∈ F, 0 ≤ v j) :
    v z - v y ≤ p (fun i : F => v i) := by
  have hf := h.pair.1
  have hs := ht.face h.face
  let π : Func L →ₗ[ℝ] (F → ℝ) := LinearMap.pi (fun i => atLabel i.val)
  let φ := p.comp π - (atLabel z - atLabel y)
  have e (w) : φ w = p (fun i : F => w i) - (w z - w y) := rfl
  have eq {w t : Func L} (hw : w ∈ A.V) (ht' : t ∈ A.V)
      (he : ∀ i ∈ F, w i = t i) : φ w = φ t := by
    rw [e,e,hs.equal_diff hf (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2
      (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2 hw ht' he,
      show (fun i : F => w i) = fun i : F => t i from funext fun i => he i i.property]
  rw [← sub_nonneg, ← e]
  apply (hs.face hf.1).row_positive φ _ _ _ _ hv hv0
  · intro w hw hw0
    rw [eq hw A.V.zero_mem hw0,map_zero]
  · rw [e,Pi.one_apply,Pi.one_apply,sub_self,sub_zero]
    exact hp _ (fun _ => zero_le_one)
  rintro w ⟨hw,T,hT,h0,h1⟩
  obtain ⟨r,hr,hr0,hr1,hbin⟩ := hs.lift hf.1 hT
  have he (j) (hj : j ∈ F) : w j = r j :=
    if h' : j ∈ T then (h0 j h').trans (hr0 _ h').symm
    else (h1 _ hj h').trans (hr1 _ hj h').symm
  rw [eq hw hr he,e]
  have hn (j) (hj : j ∈ S) : 0 ≤ r j := (hbin _ hj).elim
    (fun e => e.ge) (fun e => zero_le_one.trans_eq e.symm)
  have hnf (j) (hj : j ∈ F) := hn j (hf.1.1 hj)
  have hz1 : r z ≤ 1 := (hbin z (Finset.mem_sdiff.mp hz).1).elim
    (fun e => e.le.trans zero_le_one) (fun e => e.le)
  rcases hbin x (Finset.mem_sdiff.mp hx).1 with ex|ex
  · rcases hbin y (Finset.mem_sdiff.mp hy).1 with ey|ey
    · obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr hT.2.1.2
      obtain ⟨hi,hni⟩ := Finset.mem_sdiff.mp hi
      exact (h.ridge_slack ht hx hy hu hb hd hT hr hn hr0 hi
        (by rw [hr1 _ hi hni]; norm_num) ex ey).elim
    linarith [hp (fun i : F => r i) (fun i => hnf _ i.property)]
  linarith [hdp r hr hnf]

#print axioms TwoLevel.row_positive
#print axioms FirstLoss.envelope
end Winter.Cloud
