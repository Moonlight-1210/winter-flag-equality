import WinterSunSlack

/-! Every facet of the displayed hull has a normalized binary slack. -/
noncomputable section
open scoped Classical
namespace Winter.Sun
variable {u : E → ℝ} {b : ℝ}

private theorem leaf_row (j : Fin 3) (hp : 0 < neg u (j,true))
    (hn : ∀ i, 0 ≤ neg u i) (he : ∀ w, u (col w) = b - weight (neg u) w)
    (hm : ∀ w, weight (neg u) w ≤ b) : Witness u := by
  let d := neg u
  let q : Node → ℝ := fun n =>
    if n.2 then (if n.1=j then 1 else 0)
    else if n.1 ≠ j ∧ 0 < d n then 1 else 0
  have hb (n) : q n = 0 ∨ q n = 1 := by
    unfold q
    split <;> split <;> simp
  have hq (f : Fin 3 → Bool) : weight q (.inl f) = if f j then 1 else 0 := by
    rw [weight_inl,Finset.sum_eq_single j]
    · simp [q]
    · intro i _ h; simp [q,h]
    simp
  have hsum : ∑ i : Fin 3, d (i,true) ≤ b := by
    have hh := hm allLeaves
    simpa [allLeaves,weight_inl,d] using hh
  refine clique_row hb ⟨(j,true),by simp [q]⟩ ?_ ?_ ?_
  · rintro ⟨i,t⟩ h
    cases t
    · exact (show i ≠ j ∧ 0 < d (i,false) by simpa [q] using h).2
    have e : i = j := by simpa [q] using h
    rwa [e]
  · rintro (f|⟨i,c⟩)
    · rw [hq]; split <;> simp
    rw [weight_inr]
    by_cases e : i=j
    · cases c <;> simp [q,e]
    cases c <;> by_cases h : 0 < d (i,false) <;> simp [q,e,h]
  intro w hw
  rw [he,sub_pos]
  rcases w with f|⟨i,c⟩
  · have hj : f j = false := by simpa [hq] using hw
    rw [weight_inl]
    refine lt_of_lt_of_le (Finset.sum_lt_sum ?_ ⟨j,Finset.mem_univ _,?_⟩) hsum
    · intro a _
      split
      · exact le_rfl
      exact hn _
    simpa [hj] using hp
  rw [weight_inr] at hw ⊢
  by_cases e : i=j
  · subst i
    have hc : c = false := by cases c <;> simp [q] at hw ⊢
    have h := hm (.inr (j,true))
    rw [weight_inr] at h
    simp only [hc,if_true,Bool.false_eq_true,if_false] at h ⊢
    linarith
  have h0 : d (i,false) = 0 := by
    apply le_antisymm _ (hn _)
    by_contra! h
    cases c <;> simp [q,e,d,h] at hw
  have hgap : d (i,true) < b := by
    have he' : d (i,true) = ∑ a : Fin 3, if a = i then d (a,true) else 0 := by simp
    rw [he']
    refine lt_of_lt_of_le (Finset.sum_lt_sum ?_ ⟨j,Finset.mem_univ _,?_⟩) hsum
    · intro a _
      split
      · exact le_rfl
      exact hn _
    simpa [Ne.symm e] using hp
  change d (i,false) + (if c then d (i,true) else 0) < _
  rw [h0,zero_add]
  split
  · exact hgap
  exact lt_of_le_of_lt (hn _) hgap

private theorem core_row (j : Fin 3) (hp : 0 < neg u (j,false))
    (hz : ∀ i, neg u (i,true) = 0) (hn : ∀ i, 0 ≤ neg u i)
    (he : ∀ w, u (col w) = b - weight (neg u) w)
    (hm : ∀ w, weight (neg u) w ≤ b) : Witness u := by
  let q : Node → ℝ := fun n => if n.2 = false ∧ 0 < neg u n then 1 else 0
  have hb (n) : q n = 0 ∨ q n = 1 := by unfold q; split <;> simp
  have hpos : 0 < b := lt_of_lt_of_le hp (by simpa [weight_inr] using hm (.inr (j,false)))
  refine clique_row hb ⟨(j,false),by simp [q,hp]⟩ ?_ ?_ ?_
  · intro n h
    exact (show n.2 = false ∧ 0 < neg u n by simpa [q] using h).2
  · rintro (f|⟨i,c⟩)
    · simp [weight_inl,q]
    by_cases h : 0 < neg u (i,false) <;> simp [weight_inr,q,h]
  intro w hw
  rw [he,sub_pos]
  rcases w with f|⟨i,c⟩
  · simpa [weight_inl,hz] using hpos
  have h0 : neg u (i,false) = 0 := by
    apply le_antisymm _ (hn _)
    by_contra! h
    simp [weight_inr,q,h] at hw
  simpa [weight_inr,h0,hz] using hpos

theorem find_row (hu : u ∈ A.V) (hp : ∀ x ∈ S, 0 ≤ u x)
    (hnz : ∃ i, 0 < u (atom i)) : Witness u := by
  by_cases h : ∃ n, 0 < pos u n
  · obtain ⟨n,hn⟩ := h
    exact positive_row hu hp hn
  push Not at h
  have hz (n) : pos u n = 0 := le_antisymm (h n) (hp _ (base_sub (atom_mem _)))
  have hn (n) : 0 ≤ neg u n := hp _ (base_sub (atom_mem _))
  obtain ⟨b,hb⟩ := top_values hu
  have he (w) : u (col w) = b - weight (neg u) w := by
    rw [hb]
    simp [hz,weight,Finset.sum_neg_distrib,sub_eq_add_neg]
  have hm (w) : weight (neg u) w ≤ b :=
    sub_nonneg.mp (by rw [← he]; exact hp _ (col_mem _))
  by_cases hl : ∃ j, 0 < neg u (j,true)
  · obtain ⟨j,hj⟩ := hl
    exact leaf_row j hj hn he hm
  push Not at hl
  have hl' (j) := le_antisymm (hl j) (hn _)
  obtain ⟨⟨⟨j,a⟩,c⟩,h0⟩ := hnz
  cases c
  · change 0 < neg u (j,a) at h0
    cases a
    · exact core_row j h0 hl' hn he hm
    linarith [hl' j]
  exact ((hz (j,a)).not_gt h0).elim

theorem twoLevel : A.TwoLevel S := by
  intro G hG
  by_cases he : F ⊆ G
  · have h : G = F := Finset.Subset.antisymm
      (base_face.2.2 G hG.1 he hG.2.1) he
    subst G
    refine ⟨height,height_mem,?_,?_⟩
    · intro x hx
      obtain ⟨_,rfl⟩ := base_cases hx
      simp
    intro x hx hn
    obtain ⟨_,rfl⟩ := top_cases (Finset.mem_sdiff.mpr ⟨hx,hn⟩)
    simp
  obtain ⟨u,hu,h0,hp⟩ := hG.1.2.2
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr he
  obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨i,rfl⟩ := base_cases hx
  have hlo (z) (hz : z ∈ S) : 0 ≤ u z :=
    if e : z ∈ G then (h0 z e).ge else (hp z hz e).le
  obtain ⟨v,hv,hb,⟨y,hy,hy'⟩,himp⟩ := find_row hu hlo ⟨i,hp _ (base_sub hx) hx'⟩
  have hv0 (z) (hz : z ∈ G) : v z = 0 :=
    (hb _ (hG.1.1 hz)).resolve_right (fun h => (himp z (hG.1.1 hz) h).ne' (h0 z hz))
  obtain ⟨z,hz⟩ := hG.1.2.1
  have hpos (a) (ha : a ∈ S) : 0 ≤ v a := by
    rcases hb _ ha with e|e <;> simp [e]
  have hz' := A.zeros hv hpos (hG.1.1 hz) (hv0 z hz)
  have hsub := hG.2.2 _ hz' (fun a ha => Finset.mem_filter.mpr ⟨hG.1.1 ha,hv0 a ha⟩)
    ⟨hz'.1,fun h => one_ne_zero (hy'.symm.trans (Finset.mem_filter.mp (h hy)).2)⟩
  exact ⟨v,hv,hv0,fun a ha hna =>
    (hb _ ha).resolve_left (fun e => hna (hsub (Finset.mem_filter.mpr ⟨ha,e⟩)))⟩

#print axioms twoLevel
end Winter.Sun
