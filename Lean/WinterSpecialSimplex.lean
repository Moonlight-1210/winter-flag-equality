import WinterIntegralStates

/-! The common normalized slack value is the reciprocal of an integer.
The center is the barycenter of a special simplex, and every such simplex
gives the same center and parameter. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S T F : Finset L} {x : L} {r s : ℝ}
  {c d : StrongDual ℝ (A.Space S)}

structure SpecialSimplex (A : Cloud L) (S T : Finset L) : Prop where
  subset : T ⊆ S
  meets : ∀ ⦃F⦄, A.MaxFace F S → (T \ F).card = 1

theorem CommonSlackCenter.row (hc : A.CommonSlackCenter S c r) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) : r * c (ht.row F) = 1 := by
  rw [TwoLevel.row,dif_pos hf]
  exact hc.normalized hf _ _ (ht hf).choose_spec.2.1 (ht hf).choose_spec.2.2

theorem TwoLevel.center_iff_rows (ht : A.TwoLevel S) (hr : A.Reached S) (hs : 1 < S.card) :
    A.CommonSlackCenter S c r ↔ c (A.unitVec S) = 1 ∧
      ∀ F, A.MaxFace F S → r * c (ht.row F) = 1 := by
  refine ⟨fun hc => ⟨hc.one,fun _ hf => hc.row ht hf⟩,?_⟩
  rintro ⟨h1,hc⟩
  have hpos (F) (hf : A.MaxFace F S) : 0 < r * c (A.axis S F) := by
    obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr hf.2.1.2
    rw [ht.row_axis hf hi,map_smul,smul_eq_mul,mul_left_comm,hc F hf,mul_one]
    exact (A.sl hf).2.2 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  have hp : 0 < r := by
    obtain ⟨w,hw,he⟩ := unit_decomposition hr hs
    have h : 0 < r*c (A.unitVec S) := by
      rw [← he,map_sum,Finset.mul_sum]
      refine Finset.sum_pos ?_ (facet_at hr hs)
      intro F hF
      rw [map_smul,smul_eq_mul,mul_left_comm]
      exact mul_pos (hw F hF) (hpos _ (mem_facets.mp hF))
    rwa [h1,mul_one] at h
  refine ⟨h1,positive_eval hr hs c (fun F hf =>
    (pos_of_mul_pos_right (hpos F hf) hp.le).le),?_⟩
  intro G hG u hu h0 h1
  have e : A.rep S u hu = ht.row G := by
    apply Subtype.ext
    funext i
    change u i = _
    rw [← at_mem i.property,← ev_apply,ht.row_eq hG i.property]
    split
    · exact h0 _ (by assumption)
    exact h1 _ i.property (by assumption)
  rw [e,hc _ hG]

theorem CommonSlackCenter.special (hc : A.CommonSlackCenter S c r) (ht : A.TwoLevel S)
    (hr : A.Reached S) (hs : 1 < S.card) :
    ∃ T, A.SpecialSimplex S T ∧ r = (T.card : ℝ) ∧ r • c = ∑ i ∈ T, A.ev S i := by
  have hp : ht.integralState (r • c) := fun _ hf => .inr (hc.row ht hf)
  obtain ⟨T,hT,e⟩ := ht.decompose hr hs _ hp
  refine ⟨T,⟨hT,?_⟩,?_,e⟩
  · intro F hf
    have h : (r • c) (ht.row F) = 1 := hc.row ht hf
    rw [e,ht.row_sum hf hT] at h
    exact_mod_cast h
  have h := congrArg (fun p : StrongDual ℝ (A.Space S) => p (A.unitVec S)) e
  change r*c (A.unitVec S) = (∑ i ∈ T, A.ev S i) (A.unitVec S) at h
  rw [hc.one,mul_one,sum_apply,Finset.sum_congr rfl
    (fun i hi => (ev_apply _ _ _ _).trans (A.at_unit (hT hi))),
    Finset.sum_const,nsmul_eq_mul,mul_one] at h
  exact h

theorem SpecialSimplex.nonempty (h : A.SpecialSimplex S T) (hr : A.Reached S)
    (hs : 1 < S.card) : T.Nonempty := by
  obtain ⟨F,hF⟩ := facet_at hr hs
  have hne : (T \ F).Nonempty :=
    Finset.card_pos.mp (by rw [h.meets (mem_facets.mp hF)]; norm_num)
  exact hne.mono Finset.sdiff_subset

theorem SpecialSimplex.center (h : A.SpecialSimplex S T) (ht : A.TwoLevel S)
    (hr : A.Reached S) (hs : 1 < S.card) :
    A.CommonSlackCenter S ((T.card : ℝ)⁻¹ • ∑ i ∈ T, A.ev S i) T.card := by
  have hp : (0:ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr (h.nonempty hr hs)
  rw [ht.center_iff_rows hr hs]
  constructor
  · change (T.card : ℝ)⁻¹ * (∑ i ∈ T, A.ev S i) (A.unitVec S) = 1
    rw [sum_apply,Finset.sum_congr rfl (fun i hi =>
      (ev_apply _ _ _ _).trans (A.at_unit (h.subset hi))),
      Finset.sum_const,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hp.ne']
  intro F hf
  change (T.card : ℝ) * ((T.card : ℝ)⁻¹ * (∑ i ∈ T, A.ev S i) (ht.row F)) = 1
  rw [mul_inv_cancel_left₀ hp.ne',ht.row_sum hf h.subset,h.meets hf,Nat.cast_one]

theorem SpecialSimplex.independent (h : A.SpecialSimplex S T) (ht : A.TwoLevel S)
    (hr : A.Reached S) (hs : 1 < S.card) : T.card = A.rankV T := by
  have row (i : T) : ∃ g ∈ A.V, ∀ j : T, g j = if i = j then 1 else 0 := by
    obtain ⟨F,hf,hi⟩ := avoids_vertex hr hs (h.subset i.property)
    obtain ⟨g,hg,h0,h1⟩ := ht hf
    refine ⟨g,hg,?_⟩
    intro j
    split
    · rename_i e
      subst j
      exact h1 _ (h.subset i.property) hi
    rename_i hn
    exact h0 _ (by
      by_contra hj
      have hc := Finset.card_le_one.mp (h.meets hf).le
      exact hn (Subtype.ext (hc _ (Finset.mem_sdiff.mpr ⟨i.property,hi⟩)
        _ (Finset.mem_sdiff.mpr ⟨j.property,hj⟩))))
  choose g hg e using row
  have he : A.Space T = ⊤ := by
    refine eq_top_iff.mpr ?_
    intro u _
    let v := ∑ i : T, u i • g i
    have hv : v ∈ A.V := A.V.sum_mem fun i _ => A.V.smul_mem _ (hg i)
    refine ⟨⟨v,hv⟩,funext fun j => ?_⟩
    change v j = u j
    simp [v,Finset.sum_apply,e,mul_ite]
  rw [rankV,he,finrank_top,Module.finrank_pi,Fintype.card_coe]

theorem CommonSlackCenter.unique (hc : A.CommonSlackCenter S c r)
    (hd : A.CommonSlackCenter S d s) (ht : A.TwoLevel S)
    (hr : A.Reached S) (hs : 1 < S.card) : r = s ∧ c = d := by
  let p := r • c - s • d
  have he (F) (hf : A.MaxFace F S) : p (ht.row F) = 0 := by
    change r * c _ - s * d _ = 0
    rw [hc.row ht hf,hd.row ht hf,sub_self]
  have hp : ht.integralState p := fun _ hf => .inl (he _ hf)
  obtain ⟨T,hT,e⟩ := ht.decompose hr hs p hp
  have hn : T = ∅ := by
    by_contra hh
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hh
    obtain ⟨F,hf,hn⟩ := avoids_vertex hr hs (hT hx)
    have hh' := he F hf
    rw [e,ht.row_sum hf hT] at hh'
    have hpos : 0 < (T \ F).card :=
      Finset.card_pos.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hx,hn⟩⟩
    exact (show (0:ℝ) < (T \ F).card by exact_mod_cast hpos).ne' hh'
  rw [hn,Finset.sum_empty] at e
  have eq : r • c = s • d := sub_eq_zero.mp e
  have h (v) : r * c v = s * d v := congrArg (fun f : StrongDual ℝ (A.Space S) => f v) eq
  have ha := h (A.unitVec S)
  rw [hc.one,hd.one,mul_one,mul_one] at ha
  subst s
  obtain ⟨F,hF⟩ := facet_at hr hs
  have hne : r ≠ 0 := by
    intro h'
    have h'' := hc.row ht (mem_facets.mp hF)
    simp [h'] at h''
  exact ⟨rfl,ContinuousLinearMap.ext (fun v => mul_left_cancel₀ hne (h v))⟩

#print axioms TwoLevel.center_iff_rows
#print axioms CommonSlackCenter.special
#print axioms SpecialSimplex.center
#print axioms SpecialSimplex.independent
#print axioms CommonSlackCenter.unique
end Winter.Cloud
