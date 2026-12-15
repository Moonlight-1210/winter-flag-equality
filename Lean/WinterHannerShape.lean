import WinterDecompose

/-!
Nondegenerate alternatives in the Hanner recursion. A two-dimensional
free sum of two segments is explicitly a product after a change of axes.
-/
noncomputable section
open Set Module
open scoped Classical Pointwise
namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Q K : Set E} [FiniteDimensional ℝ E]

namespace Hanner
abbrev rank (K : Set E) := finrank ℝ (Submodule.span ℝ K)

omit [FiniteDimensional ℝ E] in
theorem span_of_zero (h : (0:E) ∈ P) : vectorSpan ℝ P = Submodule.span ℝ P := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ h]
  simp

theorem product_shape (hp : Hanner P) (hq : Hanner Q)
    (hpn : P.Nontrivial) (hqn : Q.Nontrivial)
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q)) :
    ProductShape (P+Q) :=
  ⟨P,Q,hpn,hqn,.of_hanner hp,.of_hanner hq,by
    rw [span_of_zero hp.central.zero,span_of_zero hq.central.zero]; exact hd,rfl⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem singleton_of_trivial (h : ¬ P.Nontrivial) (h0 : (0:E) ∈ P) : P = {0} := by
  ext x
  exact ⟨fun hx => (show x = 0 from by_contra fun hn => h ⟨x,hx,0,h0,hn⟩),
    fun hx => (show x = 0 from hx).symm ▸ h0⟩

def Split (K : Set E) : Prop :=
  ∃ P Q : Set E, Hanner P ∧ Hanner Q ∧ P.Nontrivial ∧ Q.Nontrivial ∧
    Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q) ∧
    (K = P + Q ∨ K = convexHull ℝ (P ∪ Q))

theorem alternatives (hk : Hanner K) :
    (∃ x : E, K = convexHull ℝ ({x,-x} : Set E)) ∨ Split K := by
  induction hk with
  | point => exact .inl ⟨0,by simp⟩
  | segment x => exact .inl ⟨x,rfl⟩
  | @product P Q hp hq hd ihp ihq =>
    by_cases h₁ : P.Nontrivial
    · by_cases h₂ : Q.Nontrivial
      · exact .inr ⟨_,_,hp,hq,h₁,h₂,hd,.inl rfl⟩
      simpa [singleton_of_trivial h₂ hq.central.zero] using ihp
    simpa [singleton_of_trivial h₁ hp.central.zero] using ihq
  | @free P Q hp hq hd ihp ihq =>
    have cp : Convex ℝ P := (HannerFace.of_hanner hp).convex
    have cq : Convex ℝ Q := (HannerFace.of_hanner hq).convex
    by_cases h₁ : P.Nontrivial
    · by_cases h₂ : Q.Nontrivial
      · exact .inr ⟨_,_,hp,hq,h₁,h₂,hd,.inr rfl⟩
      have he : Q ⊆ P := by rw [singleton_of_trivial h₂ hq.central.zero]; exact singleton_subset_iff.mpr hp.central.zero
      rw [union_eq_self_of_subset_right he,cp.convexHull_eq]
      exact ihp
    have he : P ⊆ Q := by rw [singleton_of_trivial h₁ hp.central.zero]; exact singleton_subset_iff.mpr hq.central.zero
    rw [union_eq_self_of_subset_left he,cq.convexHull_eq]
    exact ihq

theorem rank_pos (hn : K.Nontrivial) : 0 < rank K := by
  obtain ⟨x,hx,hx'⟩ := hn.exists_ne 0
  have h : ℝ ∙ x ≤ Submodule.span ℝ K :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span hx)
  exact lt_of_lt_of_le (by rw [finrank_span_singleton hx']; exact Nat.zero_lt_one)
    (Submodule.finrank_mono h)

theorem rank_lower (hp : Hanner P) (hq : Hanner Q)
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q))
    (he : K = P + Q ∨ K = convexHull ℝ (P ∪ Q)) :
    rank P + rank Q ≤ rank K := by
  have hs : P ∪ Q ⊆ K := by
    rcases he with rfl|rfl
    · rintro x (hx|hx)
      · exact mem_add.mpr ⟨x,hx,0,hq.central.zero,add_zero _⟩
      exact mem_add.mpr ⟨0,hp.central.zero,x,hx,zero_add _⟩
    exact subset_convexHull ℝ _
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ P) (Submodule.span ℝ Q)
  rw [← Submodule.span_union,hd.eq_bot,finrank_bot,add_zero] at hh
  exact hh ▸ Submodule.finrank_mono (Submodule.span_mono hs)

theorem Split.rank_ge (h : Split K) : 2 ≤ rank K := by
  obtain ⟨_,_,hp,hq,hpn,hqn,hd,he⟩ := h
  have h₁ := rank_pos hpn
  have h₂ := rank_pos hqn
  have h₃ := rank_lower hp hq hd he
  omega

omit [FiniteDimensional ℝ E] in
theorem segment_span_le (x : E) : Submodule.span ℝ (convexHull ℝ ({x,-x} : Set E)) ≤ ℝ ∙ x := by
  apply Submodule.span_le.mpr
  apply convexHull_min _ (Submodule.convex _)
  rintro _ (rfl|rfl)
  · exact Submodule.mem_span_singleton_self _
  exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)

omit [FiniteDimensional ℝ E] in
theorem segment_rank (x : E) : rank (convexHull ℝ ({x,-x} : Set E)) ≤ 1 := by
  refine le_trans (Submodule.finrank_mono (segment_span_le x)) ?_
  by_cases h : x = 0
  · rw [Submodule.span_singleton_eq_bot.mpr h,finrank_bot]
    exact Nat.zero_le _
  exact (finrank_span_singleton h).le

theorem split_of_rank (hk : Hanner K) (h : 1 < rank K) : Split K := by
  rcases hk.alternatives with ⟨x,rfl⟩|hs
  · exact (h.not_ge (segment_rank x)).elim
  exact hs

theorem diamond_product {x y : E}
    (hp : (convexHull ℝ ({x,-x} : Set E)).Nontrivial)
    (hq : (convexHull ℝ ({y,-y} : Set E)).Nontrivial)
    (hd : Disjoint (Submodule.span ℝ (convexHull ℝ ({x,-x} : Set E)))
      (Submodule.span ℝ (convexHull ℝ ({y,-y} : Set E)))) :
    ProductShape (convexHull ℝ
      (convexHull ℝ ({x,-x} : Set E) ∪ convexHull ℝ ({y,-y} : Set E))) := by
  have hx : x ≠ 0 := by intro he; simp [he] at hp
  have hy : y ≠ 0 := by intro he; simp [he] at hq
  let a := (1/2:ℝ) • (x+y)
  let b := (1/2:ℝ) • (x-y)
  have h₁ : a + b = x := by unfold a b; module
  have h₂ : a + -b = y := by unfold a b; module
  have h₃ : -a + -b = -x := by rw [← neg_add,h₁]
  have h₄ : -a + b = -y := by rw [← h₂]; abel
  have independent (r s : ℝ) (he : r • a = s • b) : r = 0 := by
    have h : (s-r) • x = (s+r) • y := by
      have hx' : x = a+b := h₁.symm
      have hy' : y = a + -b := h₂.symm
      rw [hx',hy',smul_add,smul_add,sub_smul,add_smul,sub_smul,add_smul,
        smul_neg,smul_neg,he]
      abel
    have hx' : x ∈ Submodule.span ℝ (convexHull ℝ ({x,-x} : Set E)) :=
      Submodule.subset_span (subset_convexHull ℝ _ (by simp))
    have hy' : y ∈ Submodule.span ℝ (convexHull ℝ ({y,-y} : Set E)) :=
      Submodule.subset_span (subset_convexHull ℝ _ (by simp))
    have hz := Submodule.disjoint_def.mp hd ((s-r) • x) (Submodule.smul_mem _ _ hx')
      (h.symm ▸ Submodule.smul_mem _ _ hy')
    have hz' := h.symm.trans hz
    linarith [(smul_eq_zero.mp hz).resolve_right hx,(smul_eq_zero.mp hz').resolve_right hy]
  have ha : a ≠ 0 := fun h => one_ne_zero (independent 1 0 (by simp [h]))
  have hb : b ≠ 0 := by
    intro h
    have hxy : x = y := by rw [← h₁,← h₂,h,neg_zero]
    exact hx (Submodule.disjoint_def.mp hd x
      (Submodule.subset_span (subset_convexHull ℝ _ (by simp)))
      (Submodule.subset_span (subset_convexHull ℝ _ (by simp [hxy]))))
  have hn (z : E) (hz : z ≠ 0) : (convexHull ℝ ({z,-z} : Set E)).Nontrivial :=
    ⟨z,subset_convexHull ℝ _ (by simp),0,(Hanner.segment z).central.zero,hz⟩
  have hdis : Disjoint (Submodule.span ℝ (convexHull ℝ ({a,-a} : Set E)))
      (Submodule.span ℝ (convexHull ℝ ({b,-b} : Set E))) := by
    apply Submodule.disjoint_def.mpr
    intro z hz hz'
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (segment_span_le a hz)
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (segment_span_le b hz')
    rw [← hr,independent r s (hr.trans hs.symm),zero_smul]
  have he : ({a,-a} : Set E) + ({b,-b} : Set E) =
      ({x,-x} : Set E) ∪ ({y,-y} : Set E) := by
    ext z
    rw [mem_add]
    constructor
    · rintro ⟨_,(rfl|rfl),_,(rfl|rfl),rfl⟩ <;> simp [h₁,h₂,h₃,h₄]
    rintro ((rfl|rfl)|(rfl|rfl))
    · exact ⟨a,by simp,b,by simp,h₁⟩
    · exact ⟨-a,by simp,-b,by simp,h₃⟩
    · exact ⟨a,by simp,-b,by simp,h₂⟩
    exact ⟨-a,by simp,b,by simp,h₄⟩
  rw [convexHull_convexHull_union_left,convexHull_convexHull_union_right,← he,convexHull_add]
  exact product_shape (.segment a) (.segment b) (hn a ha) (hn b hb) hdis

/-- In dimension at least two a Hanner polytope which is not a product
has dimension at least three and is a genuine free sum. -/
theorem free_of_no_product (hk : Hanner K) (hr : 1 < rank K) (hn : ¬ ProductShape K) :
    2 < rank K ∧ ∃ P Q : Set E, Hanner P ∧ Hanner Q ∧ P.Nontrivial ∧ Q.Nontrivial ∧
      Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q) ∧ K = convexHull ℝ (P ∪ Q) := by
  obtain ⟨P,Q,hp,hq,hpn,hqn,hd,he⟩ := hk.split_of_rank hr
  rcases he with rfl|he
  · exact (hn (product_shape hp hq hpn hqn hd)).elim
  refine ⟨?_,P,Q,hp,hq,hpn,hqn,hd,he⟩
  have hb := rank_lower hp hq hd (Or.inr he)
  have hp' := rank_pos hpn
  have hq' := rank_pos hqn
  by_contra! hsmall
  obtain ⟨x,rfl⟩ := hp.alternatives.resolve_right (fun h => by have := h.rank_ge; omega)
  obtain ⟨y,rfl⟩ := hq.alternatives.resolve_right (fun h => by have := h.rank_ge; omega)
  exact hn (he.symm ▸ diamond_product hpn hqn hd)

#print axioms alternatives
#print axioms diamond_product
#print axioms free_of_no_product
end Hanner
end Winter





