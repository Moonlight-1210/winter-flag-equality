import WinterRidgeOverlap

/-! In a two-level configuration, the facets avoiding a fixed
vertex are connected by ridge steps avoiding that vertex. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {F R T : Finset L} {x : L}

theorem TwoLevel.ridge_step (ht : A.TwoLevel F)
    (hr : A.MaxFace R F) (hT : A.MaxFace T F) (hx : x ∈ F) (hxr : x ∉ R) (hxt : x ∉ T)
    (hn : ¬ T ⊆ R) :
    ∃ U, A.MaxFace U F ∧ A.MaxFace (R ∩ U) R ∧ x ∉ U ∧ R ∩ T ⊂ U ∩ T := by
  obtain ⟨y,hy,hyr⟩ := Finset.not_subset.mp hn
  let φ := atLabel y - atLabel x + ∑ j ∈ R ∩ T, atLabel j (L := L)
  have e (u : Func L) : φ u = u y - u x + ∑ j ∈ R ∩ T, u j := by
    simp only [φ,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sum_apply]
    rfl
  have hz (u) (hu : u ∈ A.V) (h0 : ∀ j ∈ R, u j = 0) : φ u = 0 := by
    have he := ht.equal_diff hr (hT.1.1 hy) hyr hx hxr hu A.V.zero_mem h0
    rw [e,he,Finset.sum_eq_zero (fun j hj => h0 j (Finset.mem_inter.mp hj).1)]
    simp
  by_contra hn
  have hp (u) (hu : A.Row R u) : 0 ≤ φ u := by
    obtain ⟨hu,J,hJ,h0,h1⟩ := hu
    obtain ⟨U,hU,he⟩ := hr.1.lift_facet hJ
    obtain ⟨w,hw,hw0,hw1⟩ := ht hU
    have hrow : A.Row F w := ⟨hw,U,hU,hw0,hw1⟩
    have ha : φ (u-w) = 0 := hz _ (A.V.sub_mem hu hw) (by
      intro j hj
      rw [Pi.sub_apply]
      by_cases h : j ∈ J
      · rw [h0 j h,hw0 j ((he j hj).mpr h),sub_self]
      rw [h1 j hj h,hw1 j (hr.1.1 hj) (mt (he j hj).mp h),sub_self])
    rw [map_sub] at ha
    rw [sub_eq_zero.mp ha,e]
    have hi (j) (hj : j ∈ R ∩ T) := (hrow.effect j (hr.1.1 (Finset.mem_inter.mp hj).1)).1
    have hm := Finset.sum_nonneg hi
    have hwy := hrow.effect _ (hT.1.1 hy)
    have hwx := hrow.effect _ hx
    by_cases hsub : R ∩ T ⊆ U
    · by_cases hxu : x ∈ U
      · linarith [hw0 _ hxu]
      by_cases hyu : y ∈ U
      · have eq : R ∩ U = J := by
          ext j
          exact ⟨fun hj => (he j (Finset.mem_inter.mp hj).1).mp (Finset.mem_inter.mp hj).2,
            fun hj => Finset.mem_inter.mpr ⟨hJ.1.1 hj,(he _ (hJ.1.1 hj)).mpr hj⟩⟩
        apply False.elim
        exact hn ⟨U,hU,eq.symm ▸ hJ,hxu,
          ⟨fun j hj => Finset.mem_inter.mpr ⟨hsub hj,(Finset.mem_inter.mp hj).2⟩,
           fun hh => hyr (Finset.mem_inter.mp (hh (Finset.mem_inter.mpr ⟨hyu,hy⟩))).1⟩⟩
      linarith [hw1 _ (hT.1.1 hy) hyu]
    obtain ⟨j,hj,hju⟩ := Finset.not_subset.mp hsub
    have hjw := hw1 j (hr.1.1 (Finset.mem_inter.mp hj).1) hju
    linarith [Finset.single_le_sum hi hj]
  obtain ⟨v,hv,h0,h1⟩ := ht hT
  have hrow : A.Row F v := ⟨hv,T,hT,h0,h1⟩
  have h := (ht.face hr.1).row_positive φ hz (by rw [e];simp) hp v hv
    (fun i hi => (hrow.effect i (hr.1.1 hi)).1)
  rw [e,h0 y hy,h1 x hx hxt,Finset.sum_eq_zero (fun j hj => h0 j (Finset.mem_inter.mp hj).2)] at h
  norm_num at h

theorem TwoLevel.ridge_constant (ht : A.TwoLevel F)
    (P : Finset L → Prop) (hx : x ∈ F)
    (he : ∀ U V, A.MaxFace U F → A.MaxFace V F → A.MaxFace (U ∩ V) U →
      x ∉ U → x ∉ V → P U → P V)
    {R : Finset L} (hr : A.MaxFace R F) (hT : A.MaxFace T F) (hxr : x ∉ R) (hxt : x ∉ T) (h : P R) : P T := by
  by_cases hn : T ⊆ R
  · have eq := Finset.Subset.antisymm hn (hT.2.2 _ hr.1 hn hr.2.1)
    rwa [eq]
  obtain ⟨U,hu,hj,hxu,hl⟩ := ht.ridge_step hr hT hx hxr hxt hn
  exact ht.ridge_constant P hx he hu hT hxu hxt (he R U hr hu hj hxr hxu h)
termination_by T.card - (R ∩ T).card
decreasing_by
  have := Finset.card_lt_card hl
  have := Finset.card_le_card (show U ∩ T ⊆ T from Finset.inter_subset_right)
  omega

#print axioms TwoLevel.ridge_step
#print axioms TwoLevel.ridge_constant
end Winter.Cloud
