import WinterStarExtension

/-! Linear extension constrained to preserve constants.
The necessary inequalities are indexed by all subsets of the blocks. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F G : Finset L} {a : ℝ}

def UnitalLiftBound (A : Cloud L) (S G : Finset L) (a : ℝ) : Prop :=
  ∃ R : (G → ℝ) →ₗ[ℝ] Func L, (∀ u, R u ∈ A.V) ∧
    (∀ u (i : G), R u i = u i) ∧ (∀ z ∈ S, R 1 z = 1) ∧
    ∀ u, (∀ i, |u i| ≤ 1) → ∀ z ∈ S, |R u z| ≤ a

theorem UnitalLiftBound.linear (h : A.UnitalLiftBound S G a) :
    A.LinearLiftBound S G a := by
  obtain ⟨R,hm,he,_,hb⟩ := h
  exact ⟨R,hm,he,hb⟩

/-- A general upper bound from subtracting a fixed evaluation. -/
theorem LinearLiftBound.unital (h : A.LinearLiftBound S G a) (hn : G.Nonempty) :
    A.UnitalLiftBound S G (2*a+1) := by
  obtain ⟨R,hm,he,hb⟩ := h
  obtain ⟨i,hi⟩ := hn
  let j : G := ⟨i,hi⟩
  let f := LinearMap.proj (R := ℝ) (φ := fun _ : G => ℝ) j
  let Q := R + f.smulRight (1 - R 1)
  have eq (u) (z) : Q u z = R u z + u j * (1 - R 1 z) := rfl
  refine ⟨Q,fun u => A.V.add_mem (hm _) (A.V.smul_mem _ (A.V.sub_mem A.unit (hm _))),?_,?_,?_⟩
  · intro u z
    rw [eq,he,he,Pi.one_apply]
    ring
  · intro z _
    rw [eq,Pi.one_apply]
    ring
  intro u hu z hz
  have ht := hb 1 (by simp) z hz
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h1 := mul_le_of_le_one_left (abs_nonneg (1-R 1 z)) (hu j)
  have h2 := abs_sub 1 (R 1 z)
  rw [abs_one] at h2
  linarith [hb u hu z hz]

namespace StarData
variable {x y : L} (D : StarData A S F)

def quota (G : Finset L) (a : ℝ) (y : L) : ℝ :=
  D.kept G y + (1-a)/2 * D.missing G y

def weight (G : Finset L) (a : ℝ) (y : L) : ℝ := max 0 (D.quota G a y)

theorem quota_eq (hx : x ∈ S \ F) (G : Finset L) (a : ℝ) (hy : y ∈ S \ F) :
    D.quota G a y = (D.block x).card - (a+1)/2 * D.missing G y := by
  rw [quota,D.same_card hx hy,← D.total G y]
  ring

theorem weight_le (ha : 1 ≤ a) (G : Finset L) (y : L) :
    D.weight G a y ≤ D.kept G y := by
  have hm : 0 ≤ D.missing G y := Nat.cast_nonneg _
  rw [weight,quota,max_le_iff]
  exact ⟨Nat.cast_nonneg _,add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hm)⟩

/-- Partition the prescribed vertices among the tested blocks, keeping
each vertex of a tested block in that block. Unitality fixes the sum of
the images of the resulting indicator functions. -/
theorem quota_necessary (hx : x ∈ S \ F) (h : A.UnitalLiftBound S G a)
    {T : Finset L} (ht : T ⊆ S \ F) :
    ∑ y ∈ T, D.quota G a y ≤ (D.block x).card := by
  obtain ⟨R,hr,er,eo,hb⟩ := h
  rcases T.eq_empty_or_nonempty with rfl | ⟨y₀,hy₀⟩
  · rw [Finset.sum_empty]
    exact Nat.cast_nonneg _
  let label (i : G) := if D.owner i ∈ T then D.owner i else y₀
  have hl (i) : label i ∈ T := by unfold label; split <;> assumption
  let f (y : L) (i : G) : ℝ := if label i = y then 1 else 0
  have e : ∑ y ∈ T, f y = 1 := by
    ext i
    simp [Finset.sum_apply,f,hl i]
  have lb (y : L) (hy : y ∈ T) :
      D.quota G a y ≤ ∑ i ∈ D.block x, R (f y) i := by
    rw [D.same_sum hx (ht hy) (hr _),← Finset.sum_inter_add_sum_sdiff _ G]
    have ke (i) (hi : i ∈ D.block y ∩ G) : R (f y) i = 1 := by
      obtain ⟨hm,hg⟩ := Finset.mem_inter.mp hi
      rw [er _ ⟨i,hg⟩]
      simp [f,label,(Finset.mem_filter.mp hm).2,hy]
    have lo (i) (hi : i ∈ D.block y \ G) : (1-a)/2 ≤ R (f y) i := by
      have hs := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
      have hu (k) : |(1 - (2:ℝ) • f y) k| ≤ 1 := by
        change |1 - 2 * f y k| ≤ 1
        unfold f
        split <;> norm_num
      have hh := (abs_le.mp (hb _ hu _ hs)).2
      rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,eo _ hs] at hh
      linarith
    rw [Finset.sum_congr rfl ke,Finset.sum_const,nsmul_eq_mul,mul_one]
    refine add_le_add le_rfl (le_trans ?_ (Finset.sum_le_sum lo))
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    exact le_rfl
  refine (Finset.sum_le_sum lb).trans ?_
  rw [Finset.sum_comm]
  have eq (i) (hi : i ∈ D.block x) : ∑ y ∈ T, R (f y) i = 1 := by
    rw [← Finset.sum_apply,← map_sum,e,eo _ (Finset.mem_filter.mp hi).1]
  rw [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem weight_iff (_hx : x ∈ S \ F) :
    ∑ y ∈ S \ F, D.weight G a y ≤ (D.block x).card ↔
      ∀ T ⊆ S \ F, ∑ y ∈ T, D.quota G a y ≤ (D.block x).card := by
  constructor
  · intro h T ht
    have he (y) (_ : y ∈ T) : D.quota G a y ≤ D.weight G a y := le_max_right _ _
    exact (Finset.sum_le_sum he).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => le_max_left _ _)).trans h)
  intro h
  have hh := h _ (Finset.filter_subset (fun y => 0 ≤ D.quota G a y) (S \ F))
  rw [Finset.sum_filter] at hh
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hh
  intro y _
  unfold weight
  split
  · exact max_eq_right (by assumption)
  exact max_eq_left (le_of_not_ge (by assumption))

#print axioms quota_necessary
#print axioms weight_iff
end StarData
#print axioms LinearLiftBound.unital
end Winter.Cloud
