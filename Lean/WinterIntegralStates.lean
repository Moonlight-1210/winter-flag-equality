import WinterSlackCenter

/-! Functionals taking values zero and one on all normalized facet rows
are sums of distinct vertex evaluations. No lattice is fixed in advance. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F T : Finset L} {x : L}
  {p : StrongDual ℝ (A.Space S)}

theorem avoids_vertex (hr : A.Reached S) (hs : 1 < S.card) (hx : x ∈ S) :
    ∃ F, A.MaxFace F S ∧ x ∉ F := by
  by_contra! h
  obtain ⟨w,_,he⟩ := unit_decomposition hr hs
  have e := congrArg (A.ev S x) he
  rw [map_sum,ev_apply,A.at_unit hx] at e
  apply (zero_ne_one : (0:ℝ) ≠ 1)
  refine Eq.trans ?_ e
  symm
  refine Finset.sum_eq_zero fun F hF => ?_
  have hf := mem_facets.mp hF
  rw [map_smul,axis_zero_on hf (h _ hf),smul_zero]

namespace TwoLevel
variable (ht : A.TwoLevel S)

def row (F : Finset L) : A.Space S :=
  if h : A.MaxFace F S then A.rep S (ht h).choose (ht h).choose_spec.1 else 0

theorem row_eq (hf : A.MaxFace F S) {i} (hi : i ∈ S) :
    A.ev S i (ht.row F) = if i ∈ F then 0 else 1 := by
  rw [row,dif_pos hf,ev_apply,at_rep hi]
  split
  · exact (ht hf).choose_spec.2.1 _ (by assumption)
  exact (ht hf).choose_spec.2.2 _ hi (by assumption)

theorem row_axis (hf : A.MaxFace F S) (hx : x ∈ S \ F) :
    A.axis S F = A.slack F S x • ht.row F := by
  rw [row,dif_pos hf]
  exact binary_axis hf hx (ht hf).choose_spec.1 (ht hf).choose_spec.2.1
    ((ht hf).choose_spec.2.2 _ (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2)

theorem row_sum (hf : A.MaxFace F S) (hs : T ⊆ S) :
    (∑ i ∈ T, A.ev S i) (ht.row F) = ((T \ F).card : ℝ) := by
  have e (i) (hi : i ∈ T) : A.ev S i (ht.row F) = if i ∉ F then 1 else 0 := by
    rw [ht.row_eq hf (hs hi)]
    split <;> simp_all
  rw [sum_apply,Finset.sum_congr rfl e,Finset.sum_boole,
    Finset.filter_notMem_eq_sdiff]

def integralState (p : StrongDual ℝ (A.Space S)) : Prop :=
  ∀ F, A.MaxFace F S → p (ht.row F) = 0 ∨ p (ht.row F) = 1

theorem state_nonneg (hp : ht.integralState p) (F) (hf : A.MaxFace F S) :
    0 ≤ p (A.axis S F) := by
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hf.2.1.2
  have hx' := Finset.mem_sdiff.mp hx
  rw [ht.row_axis hf hx,map_smul,smul_eq_mul]
  exact mul_nonneg ((A.sl hf).2.2 _ hx'.1 hx'.2).le
    ((hp _ hf).elim (fun h => h.ge) (fun h => zero_le_one.trans_eq h.symm))

theorem state_mass (hr : A.Reached S) (hs : 1 < S.card) (hp : ht.integralState p)
    (hn : p ≠ 0) : 0 < p (A.unitVec S) := by
  have h : ‖p‖ ≤ p (A.unitVec S) := by
    have he := positive_dual_bound hr hs p (ht.state_nonneg hp)
    refine ContinuousLinearMap.opNorm_le_of_unit_norm
      ((abs_nonneg _).trans (he 0 (by simp))) ?_
    intro v hv
    rw [Real.norm_eq_abs]
    exact he v hv.le
  by_contra! hle
  apply hn
  ext v
  change p v = 0
  have hh := (p.le_opNorm v).trans (mul_nonpos_of_nonpos_of_nonneg
    (h.trans hle) (norm_nonneg _))
  rw [Real.norm_eq_abs] at hh
  exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))

private theorem pick (hr : A.Reached S) (hs : 1 < S.card) (hp : ht.integralState p)
    (hn : p ≠ 0) : ∃ i ∈ S, ∀ F, A.MaxFace F S → p (ht.row F) = 0 → i ∈ F := by
  by_contra! hh
  let Z := (A.facets S).filter fun F => p (ht.row F) = 0
  let v := ∑ F ∈ Z, ht.row F
  have he : p v = 0 := by
    unfold v
    rw [map_sum]
    exact Finset.sum_eq_zero fun _ hF => (Finset.mem_filter.mp hF).2
  have hv (i) (hi : i ∈ S) : 0 ≤ A.ev S i (v - A.unitVec S) := by
    obtain ⟨F,hf,hz,hni⟩ := hh i hi
    have hF : F ∈ Z := Finset.mem_filter.mpr ⟨mem_facets.mpr hf,hz⟩
    have hpos (G) (hG : G ∈ Z) : 0 ≤ A.ev S i (ht.row G) := by
      rw [ht.row_eq (mem_facets.mp (Finset.mem_filter.mp hG).1) hi]
      split <;> norm_num
    have h1 := Finset.single_le_sum hpos hF
    rw [ht.row_eq hf hi,if_neg hni] at h1
    unfold v
    rw [map_sub,map_sum,ev_apply _ _ _ (A.unitVec S),A.at_unit hi]
    exact sub_nonneg.mpr h1
  have h := positive_eval hr hs p (ht.state_nonneg hp) _ hv
  rw [map_sub,he] at h
  exact (ht.state_mass hr hs hp hn).not_ge (sub_nonneg.mp h)

def activeRows (p : StrongDual ℝ (A.Space S)) : Finset (Finset L) :=
  (A.facets S).filter fun F => p (ht.row F) ≠ 0

theorem decompose (hr : A.Reached S) (hs : 1 < S.card) (p : StrongDual ℝ (A.Space S))
    (hp : ht.integralState p) : ∃ T ⊆ S, p = ∑ i ∈ T, A.ev S i := by
  by_cases hn : p = 0
  · exact ⟨∅,Finset.empty_subset _,by simp [hn]⟩
  obtain ⟨i,hi,he⟩ := ht.pick hr hs hp hn
  let q := p - A.ev S i
  have hz (F) (hf : A.MaxFace F S) (h : p (ht.row F) = 0) : q (ht.row F) = 0 := by
    simp [q,ht.row_eq hf hi,h,he F hf h]
  have ho (F) (hf : A.MaxFace F S) (h : i ∉ F) : q (ht.row F) = 0 := by
    have e := (hp _ hf).resolve_left fun he' => h (he F hf he')
    simp [q,ht.row_eq hf hi,e,h]
  have hq : ht.integralState q := by
    intro F hf
    by_cases h : i ∈ F
    · simpa [q,ht.row_eq hf hi,h] using hp F hf
    exact .inl (ho _ hf h)
  obtain ⟨F,hf,hno⟩ := avoids_vertex hr hs hi
  have smaller : ht.activeRows q ⊂ ht.activeRows p := by
    constructor
    · intro G hG
      obtain ⟨hg,he'⟩ := Finset.mem_filter.mp hG
      exact Finset.mem_filter.mpr ⟨hg,fun he0 => he' (hz G (mem_facets.mp hg) he0)⟩
    intro h
    have hF : F ∈ ht.activeRows p := Finset.mem_filter.mpr
      ⟨mem_facets.mpr hf,fun h' => hno (he F hf h')⟩
    exact (Finset.mem_filter.mp (h hF)).2 (ho F hf hno)
  obtain ⟨T,hT,e⟩ := decompose hr hs q hq
  have hm : i ∉ T := by
    intro hit
    have hcard : 0 < (T \ F).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hit,hno⟩⟩
    have h := ho F hf hno
    rw [e,ht.row_sum hf hT] at h
    exact (show (0:ℝ) < (T \ F).card by exact_mod_cast hcard).ne' h
  refine ⟨insert i T,Finset.insert_subset hi hT,?_⟩
  rw [Finset.sum_insert hm,← e]
  unfold q
  abel
termination_by (ht.activeRows p).card
decreasing_by exact Finset.card_lt_card smaller

#print axioms decompose
end TwoLevel
end Winter.Cloud
