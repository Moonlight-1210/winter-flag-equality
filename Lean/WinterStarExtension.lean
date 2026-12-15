import WinterStarCompletion

/-! Separate and simultaneous extension from any nonempty proper face
of a two-level polytope with a simplex facet and simplex neighbors. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud.StarData
variable {L : Type*} {A : Cloud L} {S F G : Finset L} {x y : L} {a : ℝ}
variable (D : StarData A S F)

/-- The sorted formula uses the two smallest omission counts. This
equivalent pairwise form also covers a single block without a convention. -/
def PairBudget (G : Finset L) (a : ℝ) : Prop :=
  1 ≤ a ∧ ∀ x ∈ S \ F, ∀ y ∈ S \ F, x ≠ y →
    D.kept G x + D.kept G y ≤ a * (D.missing G x + D.missing G y)

private theorem sum_bound (B : Finset L) (v : Func L)
    (hv : ∀ i ∈ B, |v i| ≤ a) : |∑ i ∈ B, v i| ≤ a * B.card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hv).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem prescribed_bound {u : G → ℝ} (hu : ∀ i, |u i| ≤ 1) (x : L) :
    |D.prescribed G x u| ≤ D.kept G x := by
  rw [prescribed,LinearMap.sum_apply]
  have h (i) (hi : i ∈ D.block x ∩ G) : |entry G i u| ≤ 1 := by
    rw [entry_apply u (Finset.mem_inter.mp hi).2]
    apply hu
  simpa only [kept,one_mul] using sum_bound _ (fun i => entry G i u) h

private theorem block_bound (G : Finset L) {v : Func L} (hb : ∀ i ∈ S, |v i| ≤ a)
    (x : L) (c : ℝ) (hc : ∀ i ∈ G, D.owner i = x → v i = c) :
    |(∑ i ∈ D.block x, v i) - D.kept G x * c| ≤ a * D.missing G x := by
  have eq : ∑ i ∈ D.block x ∩ G, v i = D.kept G x * c := by
    have e (i) (hi : i ∈ D.block x ∩ G) : v i = c := hc i (Finset.mem_inter.mp hi).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
    rw [Finset.sum_congr rfl e,Finset.sum_const,nsmul_eq_mul]
    rfl
  rw [← Finset.sum_inter_add_sum_sdiff _ G,eq,add_sub_cancel_left]
  exact sum_bound _ _ fun i hi => hb i (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1

theorem necessary (he : A.Ex G S) (hp : G ⊂ S) (hl : A.LiftBound S G a) :
    D.PairBudget G a := by
  constructor
  · obtain ⟨i,hi⟩ := he.2.1
    obtain ⟨v,_,ev,hv⟩ := hl _ A.unit (by simp)
    simpa [ev i hi] using hv i (he.1 hi)
  intro x hx y hy ne
  let u : G → ℝ := fun i => if D.owner i = x then 1 else -1
  obtain ⟨R,hr,er,_⟩ := D.complete he hp 0
  have h (i) (hi : i ∈ G) : |R u i| ≤ 1 := by
    rw [er u ⟨i,hi⟩]
    unfold u
    split <;> norm_num
  obtain ⟨v,hv,ev,hb⟩ := hl _ (hr u) h
  have ex := (abs_le.mp (D.block_bound G hb x 1 fun i hi ho => by
    rw [ev i hi,er u ⟨i,hi⟩]
    simp [u,ho])).1
  have ey := (abs_le.mp (D.block_bound G hb y (-1) fun i hi ho => by
    rw [ev i hi,er u ⟨i,hi⟩]
    simp [u,ho,ne.symm])).2
  rw [D.same_sum hx hy hv] at ex
  rw [mul_add]
  linarith

/-- At most one prescribed sum can be too large for a zero target.
Use a multiple of that sum as the common target if necessary. -/
theorem target (he : A.Ex G S) (hp : G ⊂ S) (h : D.PairBudget G a) :
    ∃ s : (G → ℝ) →ₗ[ℝ] ℝ, ∀ u, (∀ i, |u i| ≤ 1) →
      ∀ x ∈ S \ F, |s u - D.prescribed G x u| ≤ a * D.missing G x := by
  by_cases hh : ∃ x ∈ S \ F, a * D.missing G x < D.kept G x
  · obtain ⟨x,hx,hx'⟩ := hh
    have ha : 0 < a := lt_of_lt_of_le zero_lt_one h.1
    have ht := mul_pos ha (D.misses he hp hx)
    have hb := ht.trans hx'
    let r := (D.kept G x - a * D.missing G x) / D.kept G x
    have hr : 0 ≤ r := (div_pos (sub_pos.mpr hx') hb).le
    have hl : r ≤ 1 := (div_le_one hb).mpr (sub_le_self _ ht.le)
    have er : r * D.kept G x = D.kept G x - a * D.missing G x :=
      div_mul_cancel₀ _ hb.ne'
    refine ⟨r • D.prescribed G x,?_⟩
    intro u hu y hy
    rw [LinearMap.smul_apply,smul_eq_mul]
    by_cases e : x = y
    · subst y
      rw [← sub_one_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr hl)]
      refine (mul_le_mul_of_nonneg_left (D.prescribed_bound hu x)
        (neg_nonneg.mpr (sub_nonpos.mpr hl))).trans ?_
      linarith
    have hy' := h.2 x hx y hy e
    rw [mul_add] at hy'
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hr]
    refine (add_le_add (mul_le_mul_of_nonneg_left (D.prescribed_bound hu x) hr)
      (D.prescribed_bound hu y)).trans ?_
    linarith
  push Not at hh
  refine ⟨0,fun u hu x hx => ?_⟩
  rw [LinearMap.zero_apply,zero_sub,abs_neg]
  exact (D.prescribed_bound hu x).trans (hh x hx)

theorem sufficient (he : A.Ex G S) (hp : G ⊂ S) (h : D.PairBudget G a) :
    A.LinearLiftBound S G a := by
  obtain ⟨s,hs⟩ := D.target he hp h
  obtain ⟨R,hr,er,em⟩ := D.complete he hp s
  refine ⟨R,hr,er,?_⟩
  intro u hu i hi
  by_cases hg : i ∈ G
  · rw [er u ⟨i,hg⟩]
    exact (hu _).trans h.1
  have hx := D.owner_top hi
  have hm := D.misses he hp hx
  rw [em u _ hx i (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hi,rfl⟩,hg⟩),
    abs_div,abs_of_pos hm]
  exact (div_le_iff₀ hm).mpr (hs u hu _ hx)

theorem all_costs (he : A.Ex G S) (hp : G ⊂ S) (a : ℝ) :
    (A.LiftBound S G a ↔ D.PairBudget G a) ∧
    (A.LinearLiftBound S G a ↔ D.PairBudget G a) :=
  ⟨⟨D.necessary he hp,fun h => (D.sufficient he hp h).scalar⟩,
   ⟨fun h => D.necessary he hp h.scalar,D.sufficient he hp⟩⟩

theorem two_smallest (he : A.Ex G S) (hp : G ⊂ S)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F) (ne : x ≠ y)
    (hmin : ∀ i ∈ S \ F, ∀ j ∈ S \ F, i ≠ j →
      D.missing G x + D.missing G y ≤ D.missing G i + D.missing G j) :
    D.PairBudget G a ↔
      max 1 (2 * (D.block x).card / (D.missing G x + D.missing G y) - 1) ≤ a := by
  rw [max_le_iff,sub_le_iff_le_add,div_le_iff₀
    (add_pos (D.misses he hp hx) (D.misses he hp hy))]
  have ec (i) (hi : i ∈ S \ F) :
      D.missing G i + D.kept G i = (D.block x).card := by
    rw [D.total,D.same_card hi hx]
  constructor
  · intro h
    exact ⟨h.1,by linarith [ec x hx,ec y hy,h.2 x hx y hy ne]⟩
  rintro ⟨ha,hb⟩
  refine ⟨ha,?_⟩
  intro i hi j hj hn
  have h := hb.trans (mul_le_mul_of_nonneg_left (hmin i hi j hj hn) (by linarith))
  linarith [ec i hi,ec j hj]

#print axioms all_costs
#print axioms two_smallest
end Winter.Cloud.StarData
