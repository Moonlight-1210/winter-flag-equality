import WinterUnital

/-! Exact cost of preserving the constant one. Each block contributes
a fraction of its prescribed sum. Remaining mass is put on one vertex. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud.StarData
variable {L : Type*} {A : Cloud L} {S F G : Finset L} {x y : L} {a : ℝ}
variable (D : StarData A S F)

def part (G : Finset L) (a : ℝ) (y : L) : (G → ℝ) →ₗ[ℝ] ℝ :=
  (D.weight G a y / D.kept G y) • D.prescribed G y

private theorem ratio (ha : 1 ≤ a) (G : Finset L) (y : L) :
    let r := D.weight G a y / D.kept G y
    0 ≤ r ∧ r ≤ 1 ∧ r * D.kept G y = D.weight G a y := by
  have hw : 0 ≤ D.weight G a y := le_max_left _ _
  have hb : 0 ≤ D.kept G y := Nat.cast_nonneg _
  have hl := D.weight_le ha G y
  rcases hb.eq_or_lt with he|hp
  · have e := le_antisymm (hl.trans_eq he.symm) hw
    simp [e]
  exact ⟨div_nonneg hw hb,(div_le_one hp).mpr hl,div_mul_cancel₀ _ hp.ne'⟩

theorem part_one (ha : 1 ≤ a) (G : Finset L) (y : L) :
    D.part G a y 1 = D.weight G a y := by
  rw [part,LinearMap.smul_apply,smul_eq_mul,D.prescribed_const 1 _ 1 (by intros; rfl),mul_one]
  exact (D.ratio ha G y).2.2

theorem part_bound (ha : 1 ≤ a) {u : G → ℝ} (hu : ∀ i, |u i| ≤ 1) (y : L) :
    |D.part G a y u| ≤ D.weight G a y ∧
    |D.part G a y u - D.prescribed G y u| ≤ D.kept G y - D.weight G a y := by
  obtain ⟨h0,h1,e⟩ := D.ratio ha G y
  have hb := D.prescribed_bound hu y
  rw [part,LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg h0,← sub_one_mul,
    abs_mul,abs_of_nonpos (sub_nonpos.mpr h1)]
  refine ⟨(mul_le_mul_of_nonneg_left hb h0).trans_eq e,?_⟩
  refine (mul_le_mul_of_nonneg_left hb (neg_nonneg.mpr (sub_nonpos.mpr h1))).trans ?_
  linarith

theorem unital_target (hn : G.Nonempty) (hx : x ∈ S \ F) (ha : 1 ≤ a)
    (hc : ∑ y ∈ S \ F, D.weight G a y ≤ (D.block x).card) :
    ∃ s : (G → ℝ) →ₗ[ℝ] ℝ, s 1 = (D.block x).card ∧
      ∀ u, (∀ i, |u i| ≤ 1) → ∀ y ∈ S \ F,
        |s u - D.prescribed G y u| ≤ a * D.missing G y := by
  obtain ⟨i,hi⟩ := hn
  let r := (D.block x).card - ∑ y ∈ S \ F, D.weight G a y
  have hr : 0 ≤ r := sub_nonneg.mpr hc
  let s := (∑ y ∈ S \ F, D.part G a y) + r • entry G i
  have e (u) : s u = (∑ y ∈ S \ F, D.part G a y u) + r * u ⟨i,hi⟩ := by
    unfold s
    rw [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,entry_apply _ hi]
  refine ⟨s,?_,?_⟩
  · rw [e,Pi.one_apply,mul_one,Finset.sum_congr rfl (fun y _ => D.part_one ha G y)]
    exact add_sub_cancel _ _
  intro u hu y hy
  have hw : |s u - D.part G a y u| ≤ (D.block x).card - D.weight G a y := by
    rw [e,add_sub_right_comm,← Finset.sum_erase_eq_sub hy]
    refine (abs_add_le _ _).trans ?_
    have hh := (Finset.abs_sum_le_sum_abs (fun z => D.part G a z u)
      ((S \ F).erase y)).trans (Finset.sum_le_sum (fun z _ => (D.part_bound ha hu z).1))
    rw [Finset.sum_erase_eq_sub (f := D.weight G a) hy] at hh
    rw [abs_mul,abs_of_nonneg hr]
    refine (add_le_add hh (mul_le_of_le_one_right hr (hu ⟨i,hi⟩))).trans ?_
    unfold r
    exact le_of_eq (by ring)
  refine (abs_sub_le _ (D.part G a y u) _).trans
    ((add_le_add hw (D.part_bound ha hu y).2).trans ?_)
  have hq : D.kept G y + (1-a)/2 * D.missing G y ≤ D.weight G a y := le_max_right _ _
  rw [D.same_card hx hy,← D.total G y]
  linarith

theorem unital_iff (he : A.Ex G S) (hp : G ⊂ S) (hx : x ∈ S \ F) :
    A.UnitalLiftBound S G a ↔
      1 ≤ a ∧ ∑ y ∈ S \ F, D.weight G a y ≤ (D.block x).card := by
  constructor
  · intro h
    exact ⟨(D.necessary he hp h.linear.scalar).1,
      (D.weight_iff hx).mpr fun _ ht => D.quota_necessary hx h ht⟩
  rintro ⟨ha,hc⟩
  obtain ⟨s,e,hs⟩ := D.unital_target he.2.1 hx ha hc
  obtain ⟨R,hr,er,em⟩ := D.complete he hp s
  refine ⟨R,hr,er,?_,?_⟩
  · intro i hi
    by_cases hg : i ∈ G
    · exact er 1 ⟨i,hg⟩
    have hy := D.owner_top hi
    rw [em 1 _ hy _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hi,rfl⟩,hg⟩),
      D.prescribed_const 1 _ 1 (fun _ _ => rfl),mul_one,e,D.same_card hx hy,← D.total G,
      add_sub_cancel_right,div_self (D.misses he hp hy).ne']
  intro u hu i hi
  by_cases hg : i ∈ G
  · rw [er u ⟨i,hg⟩]
    exact (hu _).trans ha
  have hy := D.owner_top hi
  have hpos := D.misses he hp hy
  rw [em u _ hy i (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hi,rfl⟩,hg⟩),
    abs_div,abs_of_pos hpos]
  exact (div_le_iff₀ hpos).mpr (hs u hu _ hy)

theorem unital_subsets (he : A.Ex G S) (hp : G ⊂ S) (hx : x ∈ S \ F) :
    A.UnitalLiftBound S G a ↔ 1 ≤ a ∧
      ∀ T ⊆ S \ F, T.Nonempty →
        2 * (D.block x).card * ((T.card:ℝ)-1) / (∑ y ∈ T, D.missing G y) - 1 ≤ a := by
  rw [D.unital_iff he hp hx,D.weight_iff hx]
  apply and_congr_right
  intro _
  have iff (T : Finset L) (ht : T ⊆ S \ F) (hn : T.Nonempty) :
      ∑ y ∈ T, D.quota G a y ≤ (D.block x).card ↔
        2 * (D.block x).card * ((T.card:ℝ)-1) / (∑ y ∈ T, D.missing G y) - 1 ≤ a := by
    have h : 0 < ∑ y ∈ T, D.missing G y :=
      Finset.sum_pos (fun _ hy => D.misses he hp (ht hy)) hn
    rw [Finset.sum_congr rfl (fun y hy => D.quota_eq hx G a (ht hy)),
      Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
      sub_le_iff_le_add,sub_le_iff_le_add,div_le_iff₀ h]
    constructor <;> intro hl <;> linarith
  refine ⟨fun h T ht hn => (iff T ht hn).mp (h T ht),?_⟩
  intro h T ht
  rcases T.eq_empty_or_nonempty with rfl|hn
  · rw [Finset.sum_empty]
    exact Nat.cast_nonneg _
  exact (iff T ht hn).mpr (h T ht hn)

#print axioms unital_iff
#print axioms unital_subsets
end Winter.Cloud.StarData
