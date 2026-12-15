import NeonSimplexRecovery

/-!
Section 3 of `SimplexObstructions.md`: complete classification of minimal failures
with a failed simplex facet of extension cost `k ≥ 3`.

- Definition `IsCoreBlockFamily k Z`: partition of coordinates into `≥ 2` blocks `(C, J)`
  with `|C| = k - 1`, `J` nonempty disjoint from `C`, and `Z = {insert j C | (C, J), j ∈ J}`.
- Necessity (`high_k_necessary`): for `k ≥ 3`, transitivity of intersection, block partition,
  elementary clique dichotomy (`core` vs `(k+1)`-set), and elimination of the `(k+1)`-set
  alternative via `Pinned` + `model_pinned_constant_of_twoLevel`.
- Sufficiency (`coreBlockFamily_sufficient`, valid for all `k ≥ 2`): two-levelness via explicit
  blockwise binary witnesses, every facet is a `HannerFace` (simplices, cross-polytopes, and
  coordinate-separated joins), hence `MinimalFailure`, `FailedSimplexFacet`, and exact costs `k`.
- Actual polytope equivalence (`simplex_classification_high_k`) in any finite-dimensional
  real normed space `E`.
-/
noncomputable section
open scoped Classical Pointwise
open AffineExtension Set
namespace Winter.Neon
open Cloud

section CoreBlockDef
variable {ι : Type*} [Fintype ι]

/-- Block-core set system of `k`-subsets of `ι`: coordinates split into `≥ 2` pairwise
disjoint blocks `(C, J)` with core `C` of size `k - 1` and nonempty remainder `J`, and `Z`
consists of all `insert j C` for `(C, J)` a block and `j ∈ J`. -/
def IsCoreBlockFamily (k : ℕ) (Z : Finset (Finset ι)) : Prop :=
  ∃ blocks : Finset (Finset ι × Finset ι),
    2 ≤ blocks.card ∧
    (∀ b ∈ blocks, b.1.card = k - 1 ∧ b.2.Nonempty ∧ Disjoint b.1 b.2) ∧
    (∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, b₁ ≠ b₂ → Disjoint (b₁.1 ∪ b₁.2) (b₂.1 ∪ b₂.2)) ∧
    (∀ i : ι, ∃ b ∈ blocks, i ∈ b.1 ∪ b.2) ∧
    ∀ A : Finset ι, A ∈ Z ↔ ∃ b ∈ blocks, ∃ j ∈ b.2, A = insert j b.1

omit [Fintype ι] in
theorem IsCoreBlockFamily.basic {k : ℕ} {Z : Finset (Finset ι)}
    (hk : 1 ≤ k) (h : IsCoreBlockFamily k Z) :
    Nonempty ι ∧ Z.Nonempty ∧ (∀ A ∈ Z, A.card = k) ∧
      (∀ i : ι, ∃ A ∈ Z, i ∈ A) ∧ (∃ A ∈ Z, ∃ B ∈ Z, Disjoint A B) := by
  obtain ⟨blocks, h2, hblk, hdisj, hcov, hZ⟩ := h
  have hne_blk : blocks.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b₀, hb₀⟩ := hne_blk
  obtain ⟨j₀, hj₀⟩ := (hblk b₀ hb₀).2.1
  have hne_i : Nonempty ι := ⟨j₀⟩
  have hcard : ∀ A ∈ Z, A.card = k := by
    intro A hA
    obtain ⟨b, hb, j, hj, rfl⟩ := (hZ A).mp hA
    have hnj : j ∉ b.1 := Finset.disjoint_right.mp (hblk b hb).2.2 hj
    rw [Finset.card_insert_of_notMem hnj, (hblk b hb).1]
    omega
  have hcovZ : ∀ i : ι, ∃ A ∈ Z, i ∈ A := by
    intro i
    obtain ⟨b, hb, hi⟩ := hcov i
    rcases Finset.mem_union.mp hi with hiC | hiJ
    · obtain ⟨j, hj⟩ := (hblk b hb).2.1
      exact ⟨insert j b.1, (hZ _).mpr ⟨b, hb, j, hj, rfl⟩, Finset.mem_insert_of_mem hiC⟩
    · exact ⟨insert i b.1, (hZ _).mpr ⟨b, hb, i, hiJ, rfl⟩, Finset.mem_insert_self i b.1⟩
  have hdisjZ : ∃ A ∈ Z, ∃ B ∈ Z, Disjoint A B := by
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < blocks.card)
    obtain ⟨j₁, hj₁⟩ := (hblk b₁ hb₁).2.1
    obtain ⟨j₂, hj₂⟩ := (hblk b₂ hb₂).2.1
    refine ⟨insert j₁ b₁.1, (hZ _).mpr ⟨b₁, hb₁, j₁, hj₁, rfl⟩,
      insert j₂ b₂.1, (hZ _).mpr ⟨b₂, hb₂, j₂, hj₂, rfl⟩, ?_⟩
    have hsub1 : insert j₁ b₁.1 ⊆ b₁.1 ∪ b₁.2 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxC
      · exact Finset.mem_union_right _ hj₁
      · exact Finset.mem_union_left _ hxC
    have hsub2 : insert j₂ b₂.1 ⊆ b₂.1 ∪ b₂.2 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxC
      · exact Finset.mem_union_right _ hj₂
      · exact Finset.mem_union_left _ hxC
    exact (hdisj b₁ hb₁ b₂ hb₂ hne).mono hsub1 hsub2
  exact ⟨hne_i, ⟨insert j₀ b₀.1, (hZ _).mpr ⟨b₀, hb₀, j₀, hj₀, rfl⟩⟩, hcard, hcovZ, hdisjZ⟩

end CoreBlockDef

section NecessityHighK
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- For `k ≥ 3` under the `{0, k-1}` intersection rule, non-disjointness is transitive on `Z`. -/
theorem inter_transitive_high_k {Z : Finset (Finset ι)} {k : ℕ}
    (hk : 3 ≤ k) (hcard : ∀ A ∈ Z, A.card = k)
    (hinter : ∀ A ∈ Z, ∀ B ∈ Z, A ≠ B → Disjoint A B ∨ (A ∩ B).card = k - 1)
    {A B C : Finset ι} (hA : A ∈ Z) (hB : B ∈ Z) (hC : C ∈ Z)
    (hAB : ¬ Disjoint A B) (hBC : ¬ Disjoint B C) : ¬ Disjoint A C := by
  by_cases heq1 : A = B
  · rwa [heq1]
  by_cases heq2 : B = C
  · rwa [← heq2]
  have h1 : (A ∩ B).card = k - 1 := (hinter A hA B hB heq1).resolve_left hAB
  have h2 : (B ∩ C).card = k - 1 := (hinter B hB C hC heq2).resolve_left hBC
  have hu : ((A ∩ B) ∪ (B ∩ C)).card ≤ k := by
    have hsub : (A ∩ B) ∪ (B ∩ C) ⊆ B :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left
    exact (Finset.card_le_card hsub).trans (hcard B hB).le
  have hi := Finset.card_union_add_card_inter (A ∩ B) (B ∩ C)
  have hpos : 0 < ((A ∩ B) ∩ (B ∩ C)).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  intro hdisj
  have hxA : x ∈ A := (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1
  have hxC : x ∈ C := (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2
  exact Finset.disjoint_left.mp hdisj hxA hxC

/-- Elementary clique dichotomy: in a nonempty family `K` of `k`-sets (`k ≥ 3`) where every two
distinct members meet in `k - 1` elements, either all members share a common `(k-1)`-core, or
`3 ≤ K.card` and all members lie inside a common `(k+1)`-set. -/
theorem clique_dichotomy {K : Finset (Finset ι)} {k : ℕ}
    (hk : 3 ≤ k) (hKne : K.Nonempty) (hcard : ∀ A ∈ K, A.card = k)
    (hpair : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card = k - 1) :
    (∃ C : Finset ι, C.card = k - 1 ∧ ∀ A ∈ K, C ⊆ A) ∨
    (∃ U : Finset ι, U.card = k + 1 ∧ 3 ≤ K.card ∧ ∀ A ∈ K, A ⊆ U) := by
  by_cases hc1 : K.card = 1
  · left
    obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hc1
    have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hcard A (Finset.mem_singleton_self A)]; omega)
    obtain ⟨x, hx⟩ := hAne
    refine ⟨A.erase x, ?_, fun B hB => by rw [Finset.mem_singleton.mp hB]; exact Finset.erase_subset _ _⟩
    rw [Finset.card_erase_of_mem hx, hcard A (Finset.mem_singleton_self A)]
  by_cases hc2 : K.card = 2
  · left
    obtain ⟨A, B, hne, rfl⟩ := Finset.card_eq_two.mp hc2
    refine ⟨A ∩ B, hpair A (by simp) B (by simp) hne, fun D hD => ?_⟩
    rcases Finset.mem_insert.mp hD with rfl | hD'
    · exact Finset.inter_subset_left
    · rw [Finset.mem_singleton.mp hD']; exact Finset.inter_subset_right
  have hc3 : 3 ≤ K.card := by
    have : 1 ≤ K.card := Finset.one_le_card.mpr hKne
    omega
  obtain ⟨A₁, hA₁, A₂, hA₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
  let C := A₁ ∩ A₂
  have hCcard : C.card = k - 1 := hpair A₁ hA₁ A₂ hA₂ h12
  by_cases hall : ∀ A ∈ K, C ⊆ A
  · exact Or.inl ⟨C, hCcard, hall⟩
  right
  push Not at hall
  obtain ⟨A₃, hA₃, hC3⟩ := hall
  let U := A₁ ∪ A₂
  have hUcard : U.card = k + 1 := by
    have := Finset.card_union_add_card_inter A₁ A₂
    rw [hcard A₁ hA₁, hcard A₂ hA₂] at this
    change U.card + C.card = k + k at this
    omega
  have hx1_ex : ∃ x₁, x₁ ∈ A₁ ∧ x₁ ∉ C ∧ A₁ = insert x₁ C := by
    have hs := Finset.card_sdiff_add_card_inter A₁ A₂
    rw [hcard A₁ hA₁] at hs
    change (A₁ \ A₂).card + C.card = k at hs
    have h1 : (A₁ \ A₂).card = 1 := by omega
    obtain ⟨x₁, hx₁eq⟩ := Finset.card_eq_one.mp h1
    have hx₁m : x₁ ∈ A₁ \ A₂ := hx₁eq ▸ Finset.mem_singleton_self x₁
    obtain ⟨hx₁A₁, hx₁nA₂⟩ := Finset.mem_sdiff.mp hx₁m
    refine ⟨x₁, hx₁A₁, fun h => hx₁nA₂ (Finset.mem_inter.mp h).2, ?_⟩
    ext y
    simp only [Finset.mem_insert, C, Finset.mem_inter]
    constructor
    · intro hy
      by_cases hy2 : y ∈ A₂
      · exact Or.inr ⟨hy, hy2⟩
      · left
        have : y ∈ ({x₁} : Finset ι) := hx₁eq ▸ Finset.mem_sdiff.mpr ⟨hy, hy2⟩
        exact Finset.mem_singleton.mp this
    · rintro (rfl | ⟨hy1, _⟩) <;> assumption
  have hx2_ex : ∃ x₂, x₂ ∈ A₂ ∧ x₂ ∉ C ∧ A₂ = insert x₂ C := by
    have hs := Finset.card_sdiff_add_card_inter A₂ A₁
    rw [hcard A₂ hA₂, Finset.inter_comm] at hs
    change (A₂ \ A₁).card + C.card = k at hs
    have h1 : (A₂ \ A₁).card = 1 := by omega
    obtain ⟨x₂, hx₂eq⟩ := Finset.card_eq_one.mp h1
    have hx₂m : x₂ ∈ A₂ \ A₁ := hx₂eq ▸ Finset.mem_singleton_self x₂
    obtain ⟨hx₂A₂, hx₂nA₁⟩ := Finset.mem_sdiff.mp hx₂m
    refine ⟨x₂, hx₂A₂, fun h => hx₂nA₁ (Finset.mem_inter.mp h).1, ?_⟩
    ext y
    simp only [Finset.mem_insert, C, Finset.mem_inter]
    constructor
    · intro hy
      by_cases hy1 : y ∈ A₁
      · exact Or.inr ⟨hy1, hy⟩
      · left
        have : y ∈ ({x₂} : Finset ι) := hx₂eq ▸ Finset.mem_sdiff.mpr ⟨hy, hy1⟩
        exact Finset.mem_singleton.mp this
    · rintro (rfl | ⟨_, hy2⟩) <;> assumption
  obtain ⟨x₁, hx₁A₁, hx₁nC, hA₁eq⟩ := hx1_ex
  obtain ⟨x₂, hx₂A₂, hx₂nC, hA₂eq⟩ := hx2_ex
  have hx12 : x₁ ≠ x₂ := fun h => hx₁nC (Finset.mem_inter.mpr ⟨hx₁A₁, h ▸ hx₂A₂⟩)
  have hnotC_sub : ∀ A ∈ K, ¬ (C ⊆ A) → A ⊆ U ∧ (A ∩ C).card = k - 2 := by
    intro A hA hnc
    have hne1 : A ≠ A₁ := fun h => hnc (h ▸ Finset.inter_subset_left)
    have hne2 : A ≠ A₂ := fun h => hnc (h ▸ Finset.inter_subset_right)
    have hAC_lt : (A ∩ C).card < k - 1 := by
      have hss : A ∩ C ⊂ C := ⟨Finset.inter_subset_right, fun h => hnc (h.trans Finset.inter_subset_left)⟩
      exact (Finset.card_lt_card hss).trans_eq hCcard
    have hAA1 : (A ∩ A₁).card = k - 1 := hpair A hA A₁ hA₁ hne1
    have hAA2 : (A ∩ A₂).card = k - 1 := hpair A hA A₂ hA₂ hne2
    have hx1A : x₁ ∈ A := by
      by_contra hnx1
      have heq : A ∩ A₁ = A ∩ C := by
        ext y
        simp only [Finset.mem_inter, hA₁eq, Finset.mem_insert]
        constructor
        · rintro ⟨hyA, rfl | hyC⟩
          · exact (hnx1 hyA).elim
          · exact ⟨hyA, hyC⟩
        · rintro ⟨hyA, hyC⟩; exact ⟨hyA, Or.inr hyC⟩
      rw [heq] at hAA1
      omega
    have hx2A : x₂ ∈ A := by
      by_contra hnx2
      have heq : A ∩ A₂ = A ∩ C := by
        ext y
        simp only [Finset.mem_inter, hA₂eq, Finset.mem_insert]
        constructor
        · rintro ⟨hyA, rfl | hyC⟩
          · exact (hnx2 hyA).elim
          · exact ⟨hyA, hyC⟩
        · rintro ⟨hyA, hyC⟩; exact ⟨hyA, Or.inr hyC⟩
      rw [heq] at hAA2
      omega
    have hAA1_eq : A ∩ A₁ = insert x₁ (A ∩ C) := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_insert, hA₁eq]
      constructor
      · rintro ⟨hyA, rfl | hyC⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyA, hyC⟩
      · rintro (rfl | ⟨hyA, hyC⟩)
        · exact ⟨hx1A, Or.inl rfl⟩
        · exact ⟨hyA, Or.inr hyC⟩
    have hAC_card : (A ∩ C).card = k - 2 := by
      have hn : x₁ ∉ A ∩ C := fun h => hx₁nC (Finset.mem_inter.mp h).2
      rw [hAA1_eq, Finset.card_insert_of_notMem hn] at hAA1
      omega
    have hsubA : insert x₁ (insert x₂ (A ∩ C)) ⊆ A := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hx1A
      · rcases Finset.mem_insert.mp hy' with rfl | hy''
        · exact hx2A
        · exact (Finset.mem_inter.mp hy'').1
    have hcard_ins : (insert x₁ (insert x₂ (A ∩ C))).card = k := by
      have hn2 : x₂ ∉ A ∩ C := fun h => hx₂nC (Finset.mem_inter.mp h).2
      have hn1 : x₁ ∉ insert x₂ (A ∩ C) := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hx12 h1
        · exact hx₁nC (Finset.mem_inter.mp h2).2
      rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2, hAC_card]
      omega
    have hAeq : insert x₁ (insert x₂ (A ∩ C)) = A :=
      Finset.eq_of_subset_of_card_le hsubA (by rw [hcard A hA, hcard_ins])
    refine ⟨?_, hAC_card⟩
    rw [← hAeq]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact Finset.mem_union_left _ hx₁A₁
    · rcases Finset.mem_insert.mp hy' with rfl | hy''
      · exact Finset.mem_union_right _ hx₂A₂
      · exact Finset.mem_union_left _ (Finset.inter_subset_left (Finset.mem_inter.mp hy'').2)
  obtain ⟨hA₃sub, hA₃C⟩ := hnotC_sub A₃ hA₃ hC3
  refine ⟨U, hUcard, hc3, fun A hA => ?_⟩
  by_cases hCA : C ⊆ A
  · by_contra hnsub
    have hne3 : A ≠ A₃ := fun h => hC3 (h ▸ hCA)
    obtain ⟨y, hyA, hynU⟩ := Finset.not_subset.mp hnsub
    have hynC : y ∉ C := fun hyC => hynU (Finset.mem_union_left _ (Finset.inter_subset_left hyC))
    have hAeq : insert y C = A := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzC
        · exact hyA
        · exact hCA hzC
      · rw [Finset.card_insert_of_notMem hynC, hCcard, hcard A hA]; omega
    have hAA3 : A ∩ A₃ = A₃ ∩ C := by
      rw [← hAeq]
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hzC, hz3⟩
        · exact (hynU (hA₃sub hz3)).elim
        · exact ⟨hz3, hzC⟩
      · rintro ⟨hz3, hzC⟩; exact ⟨Or.inr hzC, hz3⟩
    have hpair3 := hpair A hA A₃ hA₃ hne3
    rw [hAA3, hA₃C] at hpair3
    omega
  · exact (hnotC_sub A hA hCA).1

/-- Necessity for `k ≥ 3` (Section 3 of `SimplexObstructions.md`): any two-level model `modelFinset Z`
with uniform `k`-sets (`k ≥ 3`), covering `ι`, a disjoint pair, and the `{0, k-1}` intersection rule
must be a block-core family `IsCoreBlockFamily k Z`. -/
theorem high_k_necessary {Z : Finset (Finset ι)} {k : ℕ}
    (hk : 3 ≤ k) (hcard : ∀ A ∈ Z, A.card = k) (hcov : ∀ i : ι, ∃ A ∈ Z, i ∈ A)
    (hdisj : ∃ A ∈ Z, ∃ B ∈ Z, Disjoint A B)
    (hinter : ∀ A ∈ Z, ∀ B ∈ Z, A ≠ B → Disjoint A B ∨ (A ∩ B).card = k - 1)
    (ht : (polytope (modelFinset Z)).TwoLevel (modelFinset Z)) :
    IsCoreBlockFamily k Z := by
  let cls : Finset ι → Finset (Finset ι) := fun A => Z.filter fun B => ¬ Disjoint A B
  have hmem_self : ∀ A ∈ Z, A ∈ cls A := fun A hA => by
    refine Finset.mem_filter.mpr ⟨hA, fun hd => ?_⟩
    have h0 : A = ∅ := disjoint_self.mp hd
    have hc := hcard A hA
    rw [h0, Finset.card_empty] at hc
    omega
  have hcls_eq : ∀ A ∈ Z, ∀ B ∈ cls A, cls B = cls A := by
    intro A hA B hB
    obtain ⟨hBZ, hAB⟩ := Finset.mem_filter.mp hB
    ext D
    simp only [cls, Finset.mem_filter]
    constructor
    · rintro ⟨hDZ, hBD⟩
      exact ⟨hDZ, inter_transitive_high_k hk hcard hinter hA hBZ hDZ hAB hBD⟩
    · rintro ⟨hDZ, hAD⟩
      exact ⟨hDZ, inter_transitive_high_k hk hcard hinter hBZ hA hDZ
        (fun hd => hAB hd.symm) hAD⟩
  let classes : Finset (Finset (Finset ι)) := Z.image cls
  have hclasses_card : 2 ≤ classes.card := by
    obtain ⟨A₀, hA₀, B₀, hB₀, hAB₀⟩ := hdisj
    have hne : cls A₀ ≠ cls B₀ := fun heq => by
      have hB : B₀ ∈ cls A₀ := heq ▸ hmem_self B₀ hB₀
      exact (Finset.mem_filter.mp hB).2 hAB₀
    have hlt : 1 < classes.card :=
      Finset.one_lt_card.mpr ⟨cls A₀, Finset.mem_image_of_mem cls hA₀,
        cls B₀, Finset.mem_image_of_mem cls hB₀, hne⟩
    omega
  have hK_props : ∀ K ∈ classes, K ⊆ Z ∧ K.Nonempty ∧
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card = k - 1) ∧
      (∀ A ∈ K, ∀ B ∈ Z, B ∉ K → Disjoint A B) := by
    intro K hK
    obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hK
    refine ⟨Finset.filter_subset _ _, ⟨A₀, hmem_self A₀ hA₀⟩, ?_, ?_⟩
    · intro A hA B hB hne
      have hAZ : A ∈ Z := (Finset.mem_filter.mp hA).1
      have hBZ : B ∈ Z := (Finset.mem_filter.mp hB).1
      have hnd : ¬ Disjoint A B := by
        have hBA : B ∈ cls A := by rw [hcls_eq A₀ hA₀ A hA]; exact hB
        exact (Finset.mem_filter.mp hBA).2
      exact (hinter A hAZ B hBZ hne).resolve_left hnd
    · intro A hA B hBZ hBnK
      by_contra hnd
      have hBA : B ∈ cls A := Finset.mem_filter.mpr ⟨hBZ, hnd⟩
      rw [hcls_eq A₀ hA₀ A hA] at hBA
      exact hBnK hBA
  -- Eliminate the `(k+1)`-set alternative on every class `K ∈ classes`.
  have hK_core : ∀ K ∈ classes, ∃ C : Finset ι, C.card = k - 1 ∧ ∀ A ∈ K, C ⊆ A := by
    intro K hK
    obtain ⟨hKZ, hKne, hKpair, hKout⟩ := hK_props K hK
    rcases clique_dichotomy hk hKne (fun A hA => hcard A (hKZ hA)) hKpair with hcore | ⟨U, hUcard, hK3, hKU⟩
    · exact hcore
    · exfalso
      let M : Finset ι := U.filter fun i => U.erase i ∈ K
      have hM_card : M.card = K.card := by
        have hbij : K = M.image (fun i => U.erase i) := by
          ext A
          simp only [Finset.mem_image, M, Finset.mem_filter]
          constructor
          · intro hAK
            have hs := Finset.card_sdiff_add_card_inter U A
            rw [Finset.inter_eq_right.mpr (hKU A hAK), hUcard, hcard A (hKZ hAK)] at hs
            have h1 : (U \ A).card = 1 := by omega
            obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp h1
            have hiUA : i ∈ U \ A := hi_eq ▸ Finset.mem_singleton_self i
            obtain ⟨hiU, hinA⟩ := Finset.mem_sdiff.mp hiUA
            have hAeq : U.erase i = A := by
              apply Finset.eq_of_subset_of_card_le
              · intro x hx
                obtain ⟨hxi, hxU⟩ := Finset.mem_erase.mp hx
                by_contra hxnA
                have : x ∈ ({i} : Finset ι) := hi_eq ▸ Finset.mem_sdiff.mpr ⟨hxU, hxnA⟩
                exact hxi (Finset.mem_singleton.mp this)
              · rw [Finset.card_erase_of_mem hiU, hUcard, hcard A (hKZ hAK)]; omega
            exact ⟨i, ⟨hiU, hAeq.symm ▸ hAK⟩, hAeq⟩
          · rintro ⟨i, ⟨_, hmem⟩, rfl⟩; exact hmem
        rw [hbij]
        exact (Finset.card_image_of_injOn (fun i hi j hj hij => by
          by_contra hne
          have hiU : i ∈ U := (Finset.mem_filter.mp hi).1
          have hjU : j ∈ U := (Finset.mem_filter.mp hj).1
          have hmem : j ∈ U.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne, hjU⟩
          rw [hij] at hmem
          exact (Finset.mem_erase.mp hmem).1 rfl)).symm
      have hm3 : 3 ≤ M.card := hM_card ▸ hK3
      have hM_disj_out : ∀ B ∈ Z, B ∉ K → Disjoint M B := by
        intro B hBZ hBnK
        rw [Finset.disjoint_left]
        intro i hiM hiB
        obtain ⟨j, hjM, hji⟩ : ∃ j ∈ M, j ≠ i := by
          have : 0 < (M.erase i).card := by rw [Finset.card_erase_of_mem hiM]; omega
          obtain ⟨j, hj⟩ := Finset.card_pos.mp this
          exact ⟨j, Finset.erase_subset _ _ hj, (Finset.mem_erase.mp hj).1⟩
        have hUjK : U.erase j ∈ K := (Finset.mem_filter.mp hjM).2
        have hiUj : i ∈ U.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji, (Finset.mem_filter.mp hiM).1⟩
        exact Finset.disjoint_left.mp (hKout (U.erase j) hUjK B hBZ hBnK) hiUj hiB
      let m : ℕ := M.card
      have hmpos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        linarith
      let a : ι → ℝ := fun i => if i ∈ M then 1 / ((m : ℝ) - 1) else 0
      have ha_sum_K : ∀ A ∈ K, ∑ i ∈ A, a i = 1 := by
        intro A hAK
        have hs := Finset.card_sdiff_add_card_inter U A
        rw [Finset.inter_eq_right.mpr (hKU A hAK), hUcard, hcard A (hKZ hAK)] at hs
        have h1 : (U \ A).card = 1 := by omega
        obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp h1
        have hi₀UA : i₀ ∈ U \ A := hi₀_eq ▸ Finset.mem_singleton_self i₀
        obtain ⟨hi₀U, hi₀nA⟩ := Finset.mem_sdiff.mp hi₀UA
        have hAeq : A = U.erase i₀ := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            exact Finset.mem_erase.mpr ⟨fun h => hi₀nA (h ▸ hx), hKU A hAK hx⟩
          · rw [Finset.card_erase_of_mem hi₀U, hUcard, hcard A (hKZ hAK)]; omega
        have hi₀M : i₀ ∈ M := Finset.mem_filter.mpr ⟨hi₀U, hAeq ▸ hAK⟩
        have hAM : A ∩ M = M.erase i₀ := by
          rw [hAeq]
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨⟨hne, _⟩, hxM⟩ => ⟨hne, hxM⟩,
            fun ⟨hne, hxM⟩ => ⟨⟨hne, (Finset.mem_filter.mp hxM).1⟩, hxM⟩⟩
        have hsum' : ∑ i ∈ A, a i = ((A ∩ M).card : ℝ) * (1 / ((m : ℝ) - 1)) := by
          calc
            ∑ i ∈ A, a i = ∑ i ∈ A.filter (· ∈ M), (1 / ((m : ℝ) - 1)) := by
              rw [Finset.sum_filter]
            _ = ((A ∩ M).card : ℝ) * (1 / ((m : ℝ) - 1)) := by
              rw [Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum', hAM, Finset.card_erase_of_mem hi₀M]
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        change ((m - 1 : ℕ) : ℝ) * (1 / ((m : ℝ) - 1)) = 1
        rw [hcast, mul_one_div_cancel hmpos.ne']
      have ha_sum_out : ∀ B ∈ Z, B ∉ K → ∑ i ∈ B, a i = 0 := by
        intro B hBZ hBnK
        apply Finset.sum_eq_zero
        intro i hiB
        have hinM : i ∉ M := Finset.disjoint_right.mp (hM_disj_out B hBZ hBnK) hiB
        simp [a, hinM]
      have hpin : Pinned Z a := by
        refine ⟨⟨fun i => by unfold a; split <;> positivity, fun B hBZ => ?_⟩, ?_, ?_⟩
        · by_cases hBK : B ∈ K
          · rw [ha_sum_K B hBK]
          · rw [ha_sum_out B hBZ hBK]; exact zero_le_one
        · obtain ⟨i₀, hi₀M⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
          exact ⟨i₀, by simp [a, hi₀M, hmpos.ne']⟩
        · intro d hd0 hdt
          have hd_out : ∀ i, i ∉ M → d i = 0 := fun i hi => hd0 i (by simp [a, hi])
          have hd_eq : ∀ i ∈ M, d i = ∑ j ∈ M, d j := by
            intro i hiM
            have hUiK : U.erase i ∈ K := (Finset.mem_filter.mp hiM).2
            have h0 := hdt (U.erase i) (hKZ hUiK) (ha_sum_K _ hUiK)
            have hsum_eq : ∑ j ∈ U.erase i, d j = ∑ j ∈ M.erase i, d j := by
              have hsub : M.erase i ⊆ U.erase i :=
                Finset.erase_subset_erase i (Finset.filter_subset _ _)
              rw [← Finset.sum_subset hsub]
              intro j hjU hjM
              apply hd_out j
              intro hjm
              exact hjM (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hjU).1, hjm⟩)
            rw [hsum_eq, Finset.sum_erase_eq_sub hiM] at h0
            linarith
          have hsum_tot : ∑ j ∈ M, d j = (m : ℝ) * ∑ j ∈ M, d j := by
            calc
              ∑ j ∈ M, d j = ∑ _j ∈ M, (∑ k ∈ M, d k) := Finset.sum_congr rfl hd_eq
              _ = (m : ℝ) * ∑ j ∈ M, d j := by rw [Finset.sum_const, nsmul_eq_mul]
          have hsum0 : ∑ j ∈ M, d j = 0 := by nlinarith
          intro i
          by_cases hiM : i ∈ M
          · rw [hd_eq i hiM, hsum0]
          · exact hd_out i hiM
      obtain ⟨c, _, hc_i, hc_A⟩ := model_pinned_constant_of_twoLevel hcard hcov ht hpin
      obtain ⟨i₀, hi₀M⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
      have hc_eq1 : c = 1 / ((m : ℝ) - 1) := by
        have h1 := hc_i i₀
        have hne : a i₀ ≠ 0 := by simp [a, hi₀M, hmpos.ne']
        have h2 := h1.resolve_left hne
        simpa [a, hi₀M] using h2.symm
      have hK'_ex : ∃ K' ∈ classes, K' ≠ K := by
        obtain ⟨K₁, hK₁, K₂, hK₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < classes.card)
        by_cases h1 : K₁ = K
        · exact ⟨K₂, hK₂, fun h => h12 (h1.trans h.symm)⟩
        · exact ⟨K₁, hK₁, h1⟩
      obtain ⟨K', hK', hKK'⟩ := hK'_ex
      obtain ⟨B, hBK'⟩ := (hK_props K' hK').2.1
      have hBZ : B ∈ Z := (hK_props K' hK').1 hBK'
      have hBnK : B ∉ K := by
        intro hBK
        obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hK
        obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hK'
        exact hKK' ((hcls_eq A₂ hA₂ B hBK').symm.trans (hcls_eq A₁ hA₁ B hBK))
      have hc_eq2 : c = 1 := by
        have h1 := hc_A B hBZ
        rw [ha_sum_out B hBZ hBnK, sub_zero] at h1
        exact (h1.resolve_left one_ne_zero).symm
      have : (m : ℝ) - 1 = 1 := by
        have h1 : 1 / ((m : ℝ) - 1) = 1 := hc_eq1.symm.trans hc_eq2
        field_simp at h1
        linarith
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      linarith
  -- Assemble the blocks `(C_K, J_K)` from the equivalence classes `K ∈ classes`.
  choose core hcore_card hcore_sub using fun (K : classes) => hK_core K.val K.property
  let mkBlock : classes → Finset ι × Finset ι := fun K =>
    (core K, K.val.biUnion id \ core K)
  let blocks : Finset (Finset ι × Finset ι) := Finset.univ.image mkBlock
  have hmk_union : ∀ K : classes, (mkBlock K).1 ∪ (mkBlock K).2 = K.val.biUnion id := by
    intro K
    simp only [mkBlock, Finset.union_sdiff_self_eq_union]
    rw [Finset.union_eq_right]
    obtain ⟨A, hAK⟩ := (hK_props K.val K.property).2.1
    exact (hcore_sub K A hAK).trans (Finset.subset_biUnion_of_mem id hAK)
  have hmk_disj : ∀ K₁ K₂ : classes, K₁ ≠ K₂ →
      Disjoint (K₁.val.biUnion id) (K₂.val.biUnion id) := by
    intro K₁ K₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    obtain ⟨A₁, hA₁, hiA₁⟩ := Finset.mem_biUnion.mp hi₁
    obtain ⟨A₂, hA₂, hiA₂⟩ := Finset.mem_biUnion.mp hi₂
    have hA₂Z : A₂ ∈ Z := (hK_props K₂.val K₂.property).1 hA₂
    have hA₂nK₁ : A₂ ∉ K₁.val := by
      intro hmem
      obtain ⟨X₁, hX₁, hK₁eq⟩ := Finset.mem_image.mp K₁.property
      obtain ⟨X₂, hX₂, hK₂eq⟩ := Finset.mem_image.mp K₂.property
      apply hne
      apply Subtype.ext
      rw [← hK₁eq, ← hK₂eq]
      exact (hcls_eq X₁ hX₁ A₂ (hK₁eq ▸ hmem)).symm.trans (hcls_eq X₂ hX₂ A₂ (hK₂eq ▸ hA₂))
    exact Finset.disjoint_left.mp ((hK_props K₁.val K₁.property).2.2.2 A₁ hA₁ A₂ hA₂Z hA₂nK₁) hiA₁ hiA₂
  have hmk_inj : Function.Injective mkBlock := by
    intro K₁ K₂ heq
    by_contra hne
    have hu : K₁.val.biUnion id = K₂.val.biUnion id := by
      rw [← hmk_union K₁, ← hmk_union K₂, heq]
    obtain ⟨A, hAK₁⟩ := (hK_props K₁.val K₁.property).2.1
    have hAne : A.Nonempty := Finset.card_pos.mp (by
      rw [hcard A ((hK_props K₁.val K₁.property).1 hAK₁)]; omega)
    obtain ⟨i, hiA⟩ := hAne
    have hi1 : i ∈ K₁.val.biUnion id := Finset.mem_biUnion.mpr ⟨A, hAK₁, hiA⟩
    exact Finset.disjoint_left.mp (hmk_disj K₁ K₂ hne) hi1 (hu ▸ hi1)
  refine ⟨blocks, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_coe]
    exact hclasses_card
  · intro b hb
    obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hb
    refine ⟨hcore_card K, ?_, Finset.disjoint_sdiff⟩
    obtain ⟨A, hAK⟩ := (hK_props K.val K.property).2.1
    have hsub : core K ⊆ A := hcore_sub K A hAK
    have hs := Finset.card_sdiff_add_card_inter A (core K)
    rw [Finset.inter_eq_right.mpr hsub, hcore_card K,
      hcard A ((hK_props K.val K.property).1 hAK)] at hs
    have hpos : 0 < (A \ core K).card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    obtain ⟨hjA, hjnC⟩ := Finset.mem_sdiff.mp hj
    exact ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hAK, hjA⟩, hjnC⟩⟩
  · intro b₁ hb₁ b₂ hb₂ hne
    obtain ⟨K₁, _, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨K₂, _, rfl⟩ := Finset.mem_image.mp hb₂
    have hKne : K₁ ≠ K₂ := fun h => hne (by rw [h])
    rw [hmk_union K₁, hmk_union K₂]
    exact hmk_disj K₁ K₂ hKne
  · intro i
    obtain ⟨A, hAZ, hiA⟩ := hcov i
    let K : classes := ⟨cls A, Finset.mem_image_of_mem cls hAZ⟩
    refine ⟨mkBlock K, Finset.mem_image_of_mem mkBlock (Finset.mem_univ K), ?_⟩
    rw [hmk_union K]
    exact Finset.mem_biUnion.mpr ⟨A, hmem_self A hAZ, hiA⟩
  · intro A
    constructor
    · intro hAZ
      let K : classes := ⟨cls A, Finset.mem_image_of_mem cls hAZ⟩
      have hAK : A ∈ K.val := hmem_self A hAZ
      have hsub : core K ⊆ A := hcore_sub K A hAK
      have hs := Finset.card_sdiff_add_card_inter A (core K)
      rw [Finset.inter_eq_right.mpr hsub, hcore_card K, hcard A hAZ] at hs
      have h1 : (A \ core K).card = 1 := by omega
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp h1
      have hjAC : j ∈ A \ core K := hj_eq ▸ Finset.mem_singleton_self j
      obtain ⟨hjA, hjnC⟩ := Finset.mem_sdiff.mp hjAC
      refine ⟨mkBlock K, Finset.mem_image_of_mem mkBlock (Finset.mem_univ K),
        j, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hAK, hjA⟩, hjnC⟩, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_cases hxC : x ∈ core K
        · exact Finset.mem_insert_of_mem hxC
        · have : x ∈ ({j} : Finset ι) := hj_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hxC⟩
          exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp this))
      · rw [Finset.card_insert_of_notMem hjnC, hcore_card K, hcard A hAZ]; omega
    · rintro ⟨b, hb, j, hj, rfl⟩
      obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hjU, hjnC⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨A', hA'K, hjA'⟩ := Finset.mem_biUnion.mp hjU
      have hsub : insert j (core K) ⊆ A' := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxC
        · exact hjA'
        · exact hcore_sub K A' hA'K hxC
      have heq : insert j (core K) = A' :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_insert_of_notMem hjnC, hcore_card K,
            hcard A' ((hK_props K.val K.property).1 hA'K)]; omega)
      rw [heq]
      exact (hK_props K.val K.property).1 hA'K

end NecessityHighK

section SufficiencyHighK
variable {ι : Type*} [Fintype ι]

/-- Two-levelness of any block-core model (valid for all `k ≥ 2`). -/
theorem coreBlockFamily_twoLevel {k : ℕ} {Z : Finset (Finset ι)}
    (hk : 2 ≤ k) (h : IsCoreBlockFamily k Z) :
    (polytope (modelFinset Z)).TwoLevel (modelFinset Z) := by
  obtain ⟨hne_i, hZne, hcard, hcovZ, _⟩ := h.basic (by omega)
  have : Nonempty ι := hne_i
  obtain ⟨blocks, _, hblk, hdisj, hcov, hZ⟩ := h
  apply model_twoLevel_of_witness hZne hcard hcovZ
  intro a haB hanz
  -- Define blockwise binary witness `v : ι → ℝ`.
  have hblk_uniq : ∀ i : ι, ∃! b, b ∈ blocks ∧ i ∈ b.1 ∪ b.2 := by
    intro i
    obtain ⟨b, hb, hi⟩ := hcov i
    refine ⟨b, ⟨hb, hi⟩, fun b' ⟨hb', hi'⟩ => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj b' hb' b hb hne) hi' hi
  let blkOf (i : ι) : Finset ι × Finset ι := Classical.choose (hblk_uniq i).exists
  have hblkOf_spec (i : ι) : blkOf i ∈ blocks ∧ i ∈ (blkOf i).1 ∪ (blkOf i).2 :=
    Classical.choose_spec (hblk_uniq i).exists
  have hblkOf_eq : ∀ b ∈ blocks, ∀ i ∈ b.1 ∪ b.2, blkOf i = b := fun b hb i hi =>
    (hblk_uniq i).unique (hblkOf_spec i) ⟨hb, hi⟩
  let corePos (b : Finset ι × Finset ι) : Prop := ∃ c ∈ b.1, 0 < a c
  let v : ι → ℝ := fun i =>
    let b := blkOf i
    if hpos : corePos b then
      if i = Classical.choose hpos then 1 else 0
    else
      if i ∈ b.2 ∧ 0 < a i then 1 else 0
  have hv_bin : ∀ i : ι, v i = 0 ∨ v i = 1 := by
    intro i
    simp only [v]
    split <;> split <;> simp
  have hv_supp : ∀ i : ι, a i = 0 → v i = 0 := by
    intro i hai
    simp only [v]
    split_ifs with hpos heq hmem
    · exfalso
      have hgt := (Classical.choose_spec hpos).2
      rw [← heq, hai] at hgt
      exact lt_irrefl 0 hgt
    · rfl
    · exfalso; rw [hai] at hmem; exact lt_irrefl 0 hmem.2
    · rfl
  have hv_block_sum : ∀ b ∈ blocks, ∀ j ∈ b.2,
      (corePos b → ∑ i ∈ insert j b.1, v i = 1) ∧
      (¬ corePos b → ∑ i ∈ insert j b.1, v i = if 0 < a j then 1 else 0) := by
    intro b hb j hj
    have hnj : j ∉ b.1 := Finset.disjoint_right.mp (hblk b hb).2.2 hj
    rw [Finset.sum_insert hnj]
    have hblk_j : blkOf j = b := hblkOf_eq b hb j (Finset.mem_union_right _ hj)
    have hblk_c : ∀ c ∈ b.1, blkOf c = b := fun c hc => hblkOf_eq b hb c (Finset.mem_union_left _ hc)
    constructor
    · intro hpos
      let c₀ := Classical.choose hpos
      have hc₀ : c₀ ∈ b.1 := (Classical.choose_spec hpos).1
      have hvj : v j = 0 := by
        simp only [v, hblk_j, dif_pos hpos]
        have hne : j ≠ c₀ := fun heq => hnj (heq ▸ hc₀)
        exact if_neg hne
      have hvc : ∑ c ∈ b.1, v c = 1 := by
        rw [Finset.sum_eq_single_of_mem c₀ hc₀]
        · simp [v, hblk_c c₀ hc₀, dif_pos hpos, c₀]
        · intro c hc hne
          simp [v, hblk_c c hc, dif_pos hpos, c₀, hne]
      rw [hvj, hvc, zero_add]
    · intro hnpos
      have hvj : v j = if 0 < a j then 1 else 0 := by
        simp [v, hblk_j, dif_neg hnpos, hj]
      have hvc : ∑ c ∈ b.1, v c = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        have hnc : c ∉ b.2 := Finset.disjoint_left.mp (hblk b hb).2.2 hc
        simp [v, hblk_c c hc, dif_neg hnpos, hnc]
      rw [hvj, hvc, add_zero]
  refine ⟨slackFun k v 1, slackFun_mem_affineSpace k v 1, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_modelFinset_iff.mp hx with ⟨i, rfl⟩ | ⟨A, hA, rfl⟩
    · rw [slackFun_axis]; exact hv_bin i
    · rw [slackFun_negInd k v 1 (hcard A hA)]
      obtain ⟨b, hb, j, hj, rfl⟩ := (hZ A).mp hA
      by_cases hpos : corePos b
      · rw [(hv_block_sum b hb j hj).1 hpos, sub_self]; exact Or.inl rfl
      · rw [(hv_block_sum b hb j hj).2 hpos]
        split <;> norm_num
  · obtain ⟨i₀, hi₀⟩ := hanz
    have ha_pos : 0 < a i₀ := (haB.1 i₀).lt_of_ne (Ne.symm hi₀)
    let b := blkOf i₀
    have hb : b ∈ blocks := (hblkOf_spec i₀).1
    by_cases hpos : corePos b
    · let c₀ := Classical.choose hpos
      have hc₀ : c₀ ∈ b.1 := (Classical.choose_spec hpos).1
      refine ⟨axis c₀, axis_mem_model Z c₀, ?_⟩
      rw [slackFun_axis]
      have hbc₀ : blkOf c₀ = b := hblkOf_eq b hb c₀ (Finset.mem_union_left _ hc₀)
      simp [v, hbc₀, dif_pos hpos, c₀]
    · have hi₀J : i₀ ∈ b.2 := by
        rcases Finset.mem_union.mp (hblkOf_spec i₀).2 with hC | hJ
        · exact (hpos ⟨i₀, hC, ha_pos⟩).elim
        · exact hJ
      refine ⟨axis i₀, axis_mem_model Z i₀, ?_⟩
      rw [slackFun_axis]
      simp [v, b, dif_neg hpos, hi₀J, ha_pos]
  · intro x hx h0
    rcases mem_modelFinset_iff.mp hx with ⟨i, rfl⟩ | ⟨A, hA, rfl⟩
    · rw [slackFun_axis] at h0 ⊢
      exact hv_supp i h0
    · rw [slackFun_negInd k a 1 (hcard A hA)] at h0
      rw [slackFun_negInd k v 1 (hcard A hA)]
      obtain ⟨b, hb, j, hj, rfl⟩ := (hZ A).mp hA
      by_cases hpos : corePos b
      · rw [(hv_block_sum b hb j hj).1 hpos, sub_self]
      · have hnj : j ∉ b.1 := Finset.disjoint_right.mp (hblk b hb).2.2 hj
        have haC0 : ∑ c ∈ b.1, a c = 0 := by
          apply Finset.sum_eq_zero
          intro c hc
          have hle : a c ≤ 0 := by
            by_contra hgt
            push Not at hgt
            exact hpos ⟨c, hc, hgt⟩
          exact le_antisymm hle (haB.1 c)
        rw [Finset.sum_insert hnj, haC0, add_zero] at h0
        have haj_pos : 0 < a j := by linarith
        rw [(hv_block_sum b hb j hj).2 hpos, if_pos haj_pos, sub_self]

/-- Single-block slice of a zero-face of `slackFun k v 1` (for binary `v ∈ polyB Z`) is a
`HannerFace` whenever it is nonempty. -/
theorem coreBlock_slice_hannerFace {k : ℕ}
    {C J : Finset ι} (hJ : J.Nonempty) (hCJ : Disjoint C J)
    {v : ι → ℝ} (hv_bin : ∀ i : ι, v i = 0 ∨ v i = 1)
    (hv_le : ∀ j ∈ J, ∑ i ∈ insert j C, v i ≤ 1)
    (hcard_ins : ∀ j ∈ J, (insert j C).card = k) :
    let S_b : Finset (ι → ℝ) :=
      C.image axis ∪ J.image axis ∪ J.image (fun j => negInd (insert j C))
    let G_b : Finset (ι → ℝ) := S_b.filter fun x => slackFun k v 1 x = 0
    G_b.Nonempty → HannerFace (convexHull ℝ (G_b : Set (ι → ℝ))) := by
  intro S_b G_b hGne
  have hv_nn : ∀ i, 0 ≤ v i := fun i => (hv_bin i).elim (fun h => h.ge) (fun h => by linarith)
  by_cases hC1 : ∃ c₀ ∈ C, v c₀ = 1
  · -- Possibility 2: unique `c₀ ∈ C` has `v c₀ = 1`, all other `c ∈ C` and `j ∈ J` have `v = 0`.
    obtain ⟨c₀, hc₀C, hvc₀⟩ := hC1
    have hvc_other : ∀ c ∈ C, c ≠ c₀ → v c = 0 := by
      intro c hc hne
      obtain ⟨j₀, hj₀⟩ := hJ
      have hnj : j₀ ∉ C := Finset.disjoint_right.mp hCJ hj₀
      have hle := hv_le j₀ hj₀
      rw [Finset.sum_insert hnj] at hle
      have h2 : v c₀ + v c ≤ ∑ i ∈ C, v i := by
        have hsub : ({c₀, c} : Finset ι) ⊆ C := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hc₀C
          · rw [Finset.mem_singleton.mp hx']; exact hc
        have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hv_nn x)
        rwa [Finset.sum_pair hne.symm] at this
      linarith [hv_nn j₀, hv_nn c]
    have hvj0 : ∀ j ∈ J, v j = 0 := by
      intro j hj
      have hnj : j ∉ C := Finset.disjoint_right.mp hCJ hj
      have hle := hv_le j hj
      rw [Finset.sum_insert hnj] at hle
      have h1 : v c₀ ≤ ∑ i ∈ C, v i := Finset.single_le_sum (fun i _ => hv_nn i) hc₀C
      linarith [hv_nn j]
    let T₁ : Finset (ι → ℝ) := (C.erase c₀).image axis
    let T₂ : Finset (ι → ℝ) := J.image axis ∪ J.image (fun j => negInd (insert j C))
    have hG_eq : G_b = T₁ ∪ T₂ := by
      ext x
      simp only [G_b, S_b, T₁, T₂, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
        Finset.mem_erase]
      constructor
      · rintro ⟨(⟨c, hc, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, h0⟩
        · rw [slackFun_axis] at h0
          have hne : c ≠ c₀ := fun h => by rw [h, hvc₀] at h0; exact one_ne_zero h0
          exact Or.inl ⟨c, ⟨hne, hc⟩, rfl⟩
        · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
        · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
      · rintro (⟨c, ⟨hne, hc⟩, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact ⟨Or.inl (Or.inl ⟨c, hc, rfl⟩), by rw [slackFun_axis]; exact hvc_other c hc hne⟩
        · exact ⟨Or.inl (Or.inr ⟨j, hj, rfl⟩), by rw [slackFun_axis]; exact hvj0 j hj⟩
        · refine ⟨Or.inr ⟨j, hj, rfl⟩, ?_⟩
          rw [slackFun_negInd k v 1 (hcard_ins j hj),
            Finset.sum_insert (Finset.disjoint_right.mp hCJ hj), hvj0 j hj, zero_add]
          rw [Finset.sum_eq_single_of_mem c₀ hc₀C (fun c hc hne => hvc_other c hc hne), hvc₀, sub_self]
    -- `T₂` is a translated cross-polytope centered at `ctr = (-1/2) • ∑ c ∈ C, axis c`.
    let ctr : ι → ℝ := (-(1 / 2 : ℝ)) • ∑ c ∈ C, axis c
    let w : ι → (ι → ℝ) := fun j => axis j + (1 / 2 : ℝ) • ∑ c ∈ C, axis c
    let l : ι → (ι → ℝ) →ₗ[ℝ] ℝ := fun j => LinearMap.proj j
    have hT₂_eq : T₂ = J.image (fun j => ctr + w j) ∪ J.image (fun j => ctr - w j) := by
      dsimp only [T₂]
      congr 1
      · apply Finset.image_congr
        intro j _
        ext i
        simp only [ctr, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · apply Finset.image_congr
        intro j hj
        ext i
        simp only [ctr, w, negInd, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_apply, axis, Finset.mem_insert]
        have hsumC : (∑ c ∈ C, if i = c then (1 : ℝ) else 0) = if i ∈ C then 1 else 0 := by
          by_cases hiC : i ∈ C
          · rw [if_pos hiC, Finset.sum_eq_single_of_mem i hiC (fun c _ hne => if_neg hne.symm),
              if_pos rfl]
          · rw [if_neg hiC]
            exact Finset.sum_eq_zero fun c hc => if_neg (fun (h : i = c) => hiC (h ▸ hc))
        rw [hsumC]
        by_cases hij : i = j
        · subst hij
          have hnj : i ∉ C := Finset.disjoint_right.mp hCJ hj
          simp [hnj]
        · by_cases hiC : i ∈ C
          · simp [hij, hiC]; ring
          · simp [hij, hiC]
    have hbi : ∀ i ∈ J, ∀ j ∈ J, l i (w j) = if i = j then 1 else 0 := by
      intro i hi j _
      have hiC : i ∉ C := Finset.disjoint_right.mp hCJ hi
      simp only [l, w, LinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, axis]
      have h0 : ∑ c ∈ C, (if i = c then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun c hc => if_neg (fun (h : i = c) => hiC (h ▸ hc))
      rw [h0, mul_zero, add_zero]
    have hHT₂ : HannerFace (convexHull ℝ (T₂ : Set (ι → ℝ))) := by
      rw [hT₂_eq]
      convert hannerFace_cross_of_biorth hJ ctr w l hbi
    rw [hG_eq]
    by_cases hT₁e : (C.erase c₀).Nonempty
    · have hHT₁ : HannerFace (convexHull ℝ (T₁ : Set (ι → ℝ))) := by
        apply hannerFace_simplex_of_deltas (hT₁e.image axis)
        intro x hx
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨fun z => z c, coord_mem_affineSpace c, by simp [axis], ?_⟩
        intro y hy hne
        obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hy
        have hcc' : c ≠ c' := fun h => hne (by rw [h])
        simp [axis, hcc']
      let p : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
        { toFun := fun x i => if i ∈ C.erase c₀ then x i - x c₀ else 0
          map_add' := fun x y => by ext i; simp only [Pi.add_apply]; split <;> ring
          map_smul' := fun r x => by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split <;> ring }
      let ℓ : (ι → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x => ∑ c ∈ C.erase c₀, (x c - x c₀)
          map_add' := fun x y => by
            simp only [Pi.add_apply, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          map_smul' := fun r x => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring }
      convert hannerFace_union_of_proj_sep hHT₁ hHT₂ p ℓ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
        have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
        ext i
        change (if i ∈ C.erase c₀ then axis c i - axis c c₀ else 0) = axis c i
        simp only [axis, if_neg hne.symm, sub_zero]
        by_cases hic : i = c
        · subst hic; simp [hc]
        · simp [hic]
      · intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx1
          have hjC : j ∉ C := Finset.disjoint_right.mp hCJ hj
          ext i
          change (if i ∈ C.erase c₀ then axis j i - axis j c₀ else 0) = 0
          split_ifs with hi
          · have h1 : i ≠ j := fun h => hjC (h ▸ Finset.erase_subset _ _ hi)
            have h2 : c₀ ≠ j := fun h => hjC (h ▸ hc₀C)
            simp [axis, h1, h2]
          · rfl
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx2
          ext i
          change (if i ∈ C.erase c₀ then negInd (insert j C) i - negInd (insert j C) c₀ else 0) = 0
          split_ifs with hi
          · have hiC : i ∈ C := Finset.erase_subset _ _ hi
            simp [negInd, hiC, hc₀C]
          · rfl
      · intro x hx
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
        have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
        change ∑ c' ∈ C.erase c₀, (axis c c' - axis c c₀) = 1
        simp only [axis, if_neg hne.symm, sub_zero]
        rw [Finset.sum_eq_single_of_mem c hc (fun c' _ hne' => if_neg hne'), if_pos rfl]
      · intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx1
          have hjC : j ∉ C := Finset.disjoint_right.mp hCJ hj
          change ∑ c ∈ C.erase c₀, (axis j c - axis j c₀) = 0
          apply Finset.sum_eq_zero
          intro c hc
          have h1 : c ≠ j := fun h => hjC (h ▸ Finset.erase_subset _ _ hc)
          have h2 : c₀ ≠ j := fun h => hjC (h ▸ hc₀C)
          simp [axis, h1, h2]
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx2
          change ∑ c ∈ C.erase c₀, (negInd (insert j C) c - negInd (insert j C) c₀) = 0
          apply Finset.sum_eq_zero
          intro c hc
          have hcC : c ∈ C := Finset.erase_subset _ _ hc
          simp [negInd, hcC, hc₀C]
    · have hT₁empty : T₁ = ∅ := by
        rw [Finset.image_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.mp hT₁e
      rwa [hT₁empty, Finset.empty_union]
  · -- Possibility 1 & 3 unified: `∀ c ∈ C, v c = 0`! Every vertex of `G_b` has an explicit affine delta.
    push Not at hC1
    have hvC0 : ∀ c ∈ C, v c = 0 := fun c hc => (hv_bin c).resolve_right (hC1 c hc)
    let J₁ := J.filter fun j => v j = 1
    let J₀ := J.filter fun j => v j = 0
    have hG_mem : ∀ x, x ∈ G_b ↔
        (∃ c ∈ C, x = axis c) ∨ (∃ j ∈ J₀, x = axis j) ∨ (∃ j ∈ J₁, x = negInd (insert j C)) := by
      intro x
      simp only [G_b, S_b, J₀, J₁, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨(⟨c, hc, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, h0⟩
        · exact Or.inl ⟨c, hc, rfl⟩
        · rw [slackFun_axis] at h0
          exact Or.inr (Or.inl ⟨j, ⟨hj, h0⟩, rfl⟩)
        · rw [slackFun_negInd k v 1 (hcard_ins j hj),
            Finset.sum_insert (Finset.disjoint_right.mp hCJ hj),
            Finset.sum_eq_zero (fun c hc => hvC0 c hc), add_zero] at h0
          exact Or.inr (Or.inr ⟨j, ⟨hj, by linarith⟩, rfl⟩)
      · rintro (⟨c, hc, rfl⟩ | ⟨j, ⟨hj, hvj⟩, rfl⟩ | ⟨j, ⟨hj, hvj⟩, rfl⟩)
        · exact ⟨Or.inl (Or.inl ⟨c, hc, rfl⟩), by rw [slackFun_axis]; exact hvC0 c hc⟩
        · exact ⟨Or.inl (Or.inr ⟨j, hj, rfl⟩), by rw [slackFun_axis]; exact hvj⟩
        · refine ⟨Or.inr ⟨j, hj, rfl⟩, ?_⟩
          rw [slackFun_negInd k v 1 (hcard_ins j hj),
            Finset.sum_insert (Finset.disjoint_right.mp hCJ hj),
            Finset.sum_eq_zero (fun c hc => hvC0 c hc), add_zero, hvj, sub_self]
    apply hannerFace_simplex_of_deltas hGne
    intro x hx
    rcases (hG_mem x).mp hx with ⟨c₀, hc₀C, rfl⟩ | ⟨j₀, hj₀, rfl⟩ | ⟨j₁, hj₁, rfl⟩
    · -- Delta for `axis c₀`: `z ↦ z c₀ - ∑ j ∈ J₁, z j`
      let u : (ι → ℝ) → ℝ := fun z => z c₀ - ∑ j ∈ J₁, z j
      have hu : u ∈ affineSpace (ι → ℝ) := by
        have hs : (fun z : ι → ℝ => ∑ j ∈ J₁, z j) ∈ affineSpace (ι → ℝ) := by
          have h1 := (affineSpace (ι → ℝ)).sum_mem (t := J₁) (fun j _ => coord_mem_affineSpace j)
          convert h1 using 1
          ext z; simp [Finset.sum_apply]
        exact (affineSpace (ι → ℝ)).sub_mem (coord_mem_affineSpace c₀) hs
      refine ⟨u, hu, ?_, ?_⟩
      · have hc₀nJ₁ : c₀ ∉ J₁ := fun h => Finset.disjoint_left.mp hCJ hc₀C (Finset.mem_filter.mp h).1
        have h0 : ∑ j ∈ J₁, (if j = c₀ then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => if_neg (fun (h : j = c₀) => hc₀nJ₁ (h ▸ hj))
        simp [u, axis, h0]
      · intro y hy hne
        rcases (hG_mem y).mp hy with ⟨c, hcC, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · have hne' : c₀ ≠ c := fun h => hne (by rw [h])
          have hcnJ₁ : c ∉ J₁ := fun h => Finset.disjoint_left.mp hCJ hcC (Finset.mem_filter.mp h).1
          have h0 : ∑ j ∈ J₁, (if j = c then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => if_neg (fun (h : j = c) => hcnJ₁ (h ▸ hj))
          simp [u, axis, hne', h0]
        · have hjC : j ∉ C := Finset.disjoint_right.mp hCJ (Finset.mem_filter.mp hj).1
          have hne' : c₀ ≠ j := fun h => hjC (h ▸ hc₀C)
          have hjnJ₁ : j ∉ J₁ := fun h => by
            have h0 := (Finset.mem_filter.mp hj).2
            have h1 := (Finset.mem_filter.mp h).2
            linarith
          have h0 : ∑ j' ∈ J₁, (if j' = j then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun j' hj' => if_neg (fun (h : j' = j) => hjnJ₁ (h ▸ hj'))
          simp [u, axis, hne', h0]
        · simp only [u, negInd, Finset.mem_insert, if_pos (Or.inr hc₀C)]
          have hsum : ∑ j' ∈ J₁, (if j' = j ∨ j' ∈ C then (-1 : ℝ) else 0) = -1 := by
            rw [Finset.sum_eq_single_of_mem j hj]
            · simp
            · intro j' hj' hne'
              have hj'C : j' ∉ C := Finset.disjoint_right.mp hCJ (Finset.mem_filter.mp hj').1
              simp [hne', hj'C]
          linarith
    · -- Delta for `axis j₀` (`j₀ ∈ J₀`): `z ↦ z j₀`
      refine ⟨fun z => z j₀, coord_mem_affineSpace j₀, by simp [axis], ?_⟩
      intro y hy hne
      have hj₀J : j₀ ∈ J := (Finset.mem_filter.mp hj₀).1
      have hj₀C : j₀ ∉ C := Finset.disjoint_right.mp hCJ hj₀J
      rcases (hG_mem y).mp hy with ⟨c, hcC, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · have : j₀ ≠ c := fun h => hj₀C (h ▸ hcC)
        simp [axis, this]
      · have : j₀ ≠ j := fun h => hne (by rw [h])
        simp [axis, this]
      · have hne' : j₀ ≠ j := fun h => by
          have h0 := (Finset.mem_filter.mp hj₀).2
          have h1 := (Finset.mem_filter.mp hj).2
          rw [h] at h0; linarith
        simp [negInd, hne', hj₀C]
    · -- Delta for `negInd (insert j₁ C)` (`j₁ ∈ J₁`): `z ↦ -z j₁`
      refine ⟨fun z => -z j₁, (affineSpace _).neg_mem (coord_mem_affineSpace j₁), by simp [negInd], ?_⟩
      intro y hy hne
      have hj₁J : j₁ ∈ J := (Finset.mem_filter.mp hj₁).1
      have hj₁C : j₁ ∉ C := Finset.disjoint_right.mp hCJ hj₁J
      rcases (hG_mem y).mp hy with ⟨c, hcC, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · have : j₁ ≠ c := fun h => hj₁C (h ▸ hcC)
        simp [axis, this]
      · have hne' : j₁ ≠ j := fun h => by
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h0 := (Finset.mem_filter.mp hj).2
          rw [h] at h1; linarith
        simp [axis, hne']
      · have hne' : j₁ ≠ j := fun h => hne (by rw [h])
        simp [negInd, hne', hj₁C]

/-- Every facet of a block-core model is a `HannerFace` (valid for all `k ≥ 2`). -/
theorem coreBlockFamily_facets_hanner {k : ℕ} {Z : Finset (Finset ι)}
    (hk : 2 ≤ k) (h : IsCoreBlockFamily k Z)
    {G : Finset (ι → ℝ)} (hG : (polytope (modelFinset Z)).MaxFace G (modelFinset Z)) :
    HannerFace (convexHull ℝ (G : Set (ι → ℝ))) := by
  obtain ⟨hne_i, hZne, hcard, hcovZ, _⟩ := h.basic (by omega)
  have : Nonempty ι := hne_i
  by_cases hbase : baseFinset ι ⊆ G
  · have heq : G = baseFinset ι := Finset.Subset.antisymm
      ((model_base_maxFace hZne hcard).2.2 G hG.1 hbase hG.2.1) hbase
    subst heq
    exact hannerFace_baseFinset
  -- Extract a binary slack of the form `slackFun k v 1` vanishing exactly on `G`.
  obtain ⟨blocks, _, hblk, hdisj, hcov, hZ⟩ := h
  obtain ⟨u, hu, hu0, hupos⟩ := hG.1.2.2
  obtain ⟨d, e, hdeq⟩ := affine_decomp hu k
  have hunn : ∀ z ∈ modelFinset Z, 0 ≤ u z := fun z hz =>
    if hzG : z ∈ G then (hu0 z hzG).ge else (hupos z hz hzG).le
  have hd_nn : ∀ i : ι, 0 ≤ d i := fun i => by
    have := hunn (axis i) (axis_mem_model Z i); rwa [hdeq, slackFun_axis] at this
  have hd_le : ∀ A ∈ Z, ∑ i ∈ A, d i ≤ e := fun A hA => by
    have := hunn (negInd A) (negInd_mem_model hA)
    rw [hdeq, slackFun_negInd k d e (hcard A hA)] at this; linarith
  obtain ⟨x₀, hx₀⟩ := Finset.sdiff_nonempty.mpr hbase
  obtain ⟨hx₀b, hx₀nG⟩ := Finset.mem_sdiff.mp hx₀
  obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hx₀b
  have hdi₀ : 0 < d i₀ := by
    have := hupos (axis i₀) (axis_mem_model Z i₀) hx₀nG
    rwa [hdeq, slackFun_axis] at this
  have he_pos : 0 < e := by
    obtain ⟨A, hA, hi₀A⟩ := hcovZ i₀
    have h1 : d i₀ ≤ ∑ j ∈ A, d j := Finset.single_le_sum (fun j _ => hd_nn j) hi₀A
    linarith [hd_le A hA]
  let a : ι → ℝ := fun i => d i / e
  have haB : a ∈ polyB Z := by
    refine ⟨fun i => div_nonneg (hd_nn i) he_pos.le, fun A hA => ?_⟩
    rw [← Finset.sum_div]
    exact (div_le_one he_pos).mpr (hd_le A hA)
  -- Construct the exact blockwise binary witness `v` for `a`, whose zero face equals `G`.
  have hblk_uniq : ∀ i : ι, ∃! b, b ∈ blocks ∧ i ∈ b.1 ∪ b.2 := by
    intro i
    obtain ⟨b, hb, hi⟩ := hcov i
    refine ⟨b, ⟨hb, hi⟩, fun b' ⟨hb', hi'⟩ => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj b' hb' b hb hne) hi' hi
  let blkOf (i : ι) : Finset ι × Finset ι := Classical.choose (hblk_uniq i).exists
  have hblkOf_spec (i : ι) : blkOf i ∈ blocks ∧ i ∈ (blkOf i).1 ∪ (blkOf i).2 :=
    Classical.choose_spec (hblk_uniq i).exists
  have hblkOf_eq : ∀ b ∈ blocks, ∀ i ∈ b.1 ∪ b.2, blkOf i = b := fun b hb i hi =>
    (hblk_uniq i).unique (hblkOf_spec i) ⟨hb, hi⟩
  let corePos (b : Finset ι × Finset ι) : Prop := ∃ c ∈ b.1, 0 < a c
  let v : ι → ℝ := fun i =>
    let b := blkOf i
    if hpos : corePos b then
      if i = Classical.choose hpos then 1 else 0
    else
      if i ∈ b.2 ∧ 0 < a i then 1 else 0
  have hv_bin : ∀ i : ι, v i = 0 ∨ v i = 1 := fun i => by
    simp only [v]; split <;> split <;> simp
  have hv_supp : ∀ i : ι, a i = 0 → v i = 0 := by
    intro i hai
    simp only [v]
    split_ifs with hpos heq hmem
    · exfalso; have hgt := (Classical.choose_spec hpos).2; rw [← heq, hai] at hgt; exact lt_irrefl 0 hgt
    · rfl
    · exfalso; rw [hai] at hmem; exact lt_irrefl 0 hmem.2
    · rfl
  have hv_block_sum : ∀ b ∈ blocks, ∀ j ∈ b.2,
      (corePos b → ∑ i ∈ insert j b.1, v i = 1) ∧
      (¬ corePos b → ∑ i ∈ insert j b.1, v i = if 0 < a j then 1 else 0) := by
    intro b hb j hj
    have hnj : j ∉ b.1 := Finset.disjoint_right.mp (hblk b hb).2.2 hj
    rw [Finset.sum_insert hnj]
    have hblk_j : blkOf j = b := hblkOf_eq b hb j (Finset.mem_union_right _ hj)
    have hblk_c : ∀ c ∈ b.1, blkOf c = b := fun c hc => hblkOf_eq b hb c (Finset.mem_union_left _ hc)
    constructor
    · intro hpos
      let c₀ := Classical.choose hpos
      have hc₀ : c₀ ∈ b.1 := (Classical.choose_spec hpos).1
      have hvj : v j = 0 := by
        simp only [v, hblk_j, dif_pos hpos]
        exact if_neg (fun (heq : j = c₀) => hnj (heq ▸ hc₀))
      have hvc : ∑ c ∈ b.1, v c = 1 := by
        rw [Finset.sum_eq_single_of_mem c₀ hc₀]
        · simp [v, hblk_c c₀ hc₀, dif_pos hpos, c₀]
        · intro c hc hne; simp [v, hblk_c c hc, dif_pos hpos, c₀, hne]
      rw [hvj, hvc, zero_add]
    · intro hnpos
      have hvj : v j = if 0 < a j then 1 else 0 := by simp [v, hblk_j, dif_neg hnpos, hj]
      have hvc : ∑ c ∈ b.1, v c = 0 := Finset.sum_eq_zero fun c hc => by
        have hnc : c ∉ b.2 := Finset.disjoint_left.mp (hblk b hb).2.2 hc
        simp [v, hblk_c c hc, dif_neg hnpos, hnc]
      rw [hvj, hvc, add_zero]
  have hv_le : ∀ b ∈ blocks, ∀ j ∈ b.2, ∑ i ∈ insert j b.1, v i ≤ 1 := by
    intro b hb j hj
    by_cases hpos : corePos b
    · rw [(hv_block_sum b hb j hj).1 hpos]
    · rw [(hv_block_sum b hb j hj).2 hpos]; split <;> norm_num
  have hG_eq : G = (modelFinset Z).filter fun x => slackFun k v 1 x = 0 := by
    have hscale : ∀ z : ι → ℝ, u z = e * slackFun k a 1 z := by
      intro z
      rw [hdeq, slackFun, slackFun]
      have hsum : ∑ i : ι, d i * z i = e * ∑ i : ι, a i * z i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [a]; field_simp
      rw [hsum]; ring
    have hwG : ∀ z ∈ G, slackFun k v 1 z = 0 := by
      intro z hz
      have hu0z := hu0 z hz
      rw [hscale z] at hu0z
      have ha0z : slackFun k a 1 z = 0 := (mul_eq_zero.mp hu0z).resolve_left he_pos.ne'
      rcases mem_modelFinset_iff.mp (hG.1.1 hz) with ⟨i, rfl⟩ | ⟨A, hA, rfl⟩
      · rw [slackFun_axis] at ha0z ⊢; exact hv_supp i ha0z
      · rw [slackFun_negInd k a 1 (hcard A hA)] at ha0z
        rw [slackFun_negInd k v 1 (hcard A hA)]
        obtain ⟨b, hb, j, hj, rfl⟩ := (hZ A).mp hA
        by_cases hpos : corePos b
        · rw [(hv_block_sum b hb j hj).1 hpos, sub_self]
        · have hnj : j ∉ b.1 := Finset.disjoint_right.mp (hblk b hb).2.2 hj
          have haC0 : ∑ c ∈ b.1, a c = 0 := Finset.sum_eq_zero fun c hc =>
            le_antisymm (by by_contra hgt; push Not at hgt; exact hpos ⟨c, hc, hgt⟩) (haB.1 c)
          rw [Finset.sum_insert hnj, haC0, add_zero] at ha0z
          rw [(hv_block_sum b hb j hj).2 hpos, if_pos (by linarith : 0 < a j), sub_self]
    have hwnn : ∀ z ∈ modelFinset Z, 0 ≤ slackFun k v 1 z := by
      intro z hz
      rcases mem_modelFinset_iff.mp hz with ⟨i, rfl⟩ | ⟨A, hA, rfl⟩
      · rw [slackFun_axis]; rcases hv_bin i with h0 | h1 <;> linarith
      · rw [slackFun_negInd k v 1 (hcard A hA)]
        obtain ⟨b, hb, j, hj, rfl⟩ := (hZ A).mp hA
        linarith [hv_le b hb j hj]
    obtain ⟨z₀, hz₀⟩ := hG.1.2.1
    have hExW := (polytope (modelFinset Z)).zeros (slackFun_mem_affineSpace k v 1) hwnn
      (hG.1.1 hz₀) (hwG z₀ hz₀)
    have hGsubW : G ⊆ (modelFinset Z).filter fun z => slackFun k v 1 z = 0 :=
      fun z hz => Finset.mem_filter.mpr ⟨hG.1.1 hz, hwG z hz⟩
    have hWproper : (modelFinset Z).filter (fun z => slackFun k v 1 z = 0) ⊂ modelFinset Z := by
      refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
      have ha_pos : 0 < a i₀ := div_pos hdi₀ he_pos
      let b := blkOf i₀
      have hb : b ∈ blocks := (hblkOf_spec i₀).1
      by_cases hpos : corePos b
      · let c₀ := Classical.choose hpos
        have hc₀ : c₀ ∈ b.1 := (Classical.choose_spec hpos).1
        have h0 := (Finset.mem_filter.mp (hsub (axis_mem_model Z c₀))).2
        rw [slackFun_axis] at h0
        have hbc₀ : blkOf c₀ = b := hblkOf_eq b hb c₀ (Finset.mem_union_left _ hc₀)
        simp [v, hbc₀, dif_pos hpos, c₀] at h0
      · have hi₀J : i₀ ∈ b.2 := (Finset.mem_union.mp (hblkOf_spec i₀).2).resolve_left
          (fun hC => hpos ⟨i₀, hC, ha_pos⟩)
        have h0 := (Finset.mem_filter.mp (hsub (axis_mem_model Z i₀))).2
        rw [slackFun_axis] at h0
        simp [v, b, dif_neg hpos, hi₀J, ha_pos] at h0
    exact Finset.Subset.antisymm hGsubW (hG.2.2 _ hExW hGsubW hWproper)
  -- Decompose `G` as the disjoint union of block slices `G_b` and join them via `hannerFace_union_of_proj_sep`.
  let S_b (b : Finset ι × Finset ι) : Finset (ι → ℝ) :=
    b.1.image axis ∪ b.2.image axis ∪ b.2.image (fun j => negInd (insert j b.1))
  let G_b (b : Finset ι × Finset ι) : Finset (ι → ℝ) :=
    (S_b b).filter fun x => slackFun k v 1 x = 0
  have hS_supp : ∀ b ∈ blocks, ∀ x ∈ S_b b, ∀ i : ι, i ∉ b.1 ∪ b.2 → x i = 0 := by
    intro b _ x hx i hi
    have hi1 : i ∉ b.1 := fun h => hi (Finset.mem_union_left _ h)
    have hi2 : i ∉ b.2 := fun h => hi (Finset.mem_union_right _ h)
    rcases Finset.mem_union.mp hx with hx12 | hx3
    · rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx1
        simp [axis, show i ≠ c from fun h => hi1 (h ▸ hc)]
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx2
        simp [axis, show i ≠ j from fun h => hi2 (h ▸ hj)]
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx3
      simp [negInd, show i ≠ j from fun h => hi2 (h ▸ hj), hi1]
  have hG_biUnion : G = blocks.biUnion G_b := by
    rw [hG_eq]
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, G_b, S_b, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hxM, h0⟩
      rcases mem_modelFinset_iff.mp hxM with ⟨i, rfl⟩ | ⟨A, hA, rfl⟩
      · obtain ⟨b, hb, hi⟩ := hcov i
        refine ⟨b, hb, ?_, h0⟩
        rcases Finset.mem_union.mp hi with hi1 | hi2
        · exact Or.inl (Or.inl ⟨i, hi1, rfl⟩)
        · exact Or.inl (Or.inr ⟨i, hi2, rfl⟩)
      · obtain ⟨b, hb, j, hj, rfl⟩ := (hZ A).mp hA
        exact ⟨b, hb, Or.inr ⟨j, hj, rfl⟩, h0⟩
    · rintro ⟨b, hb, (⟨c, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨j, hj, rfl⟩, h0⟩
      · exact ⟨axis_mem_model Z c, h0⟩
      · exact ⟨axis_mem_model Z j, h0⟩
      · exact ⟨negInd_mem_model ((hZ _).mpr ⟨b, hb, j, hj, rfl⟩), h0⟩
  -- Every nonempty block slice `G_b` is a `HannerFace`.
  have hslice_H : ∀ b ∈ blocks, (G_b b).Nonempty →
      HannerFace (convexHull ℝ (G_b b : Set (ι → ℝ))) := fun b hb hne =>
    coreBlock_slice_hannerFace (hblk b hb).2.1 (hblk b hb).2.2 hv_bin (hv_le b hb)
      (fun j hj => hcard _ ((hZ _).mpr ⟨b, hb, j, hj, rfl⟩)) hne
  -- Filter to active blocks where `(G_b b).Nonempty`.
  let active := blocks.filter fun b => (G_b b).Nonempty
  have hact_sub : active ⊆ blocks := Finset.filter_subset _ _
  have hact_eq : G = active.biUnion G_b := by
    rw [hG_biUnion]
    ext x
    simp only [Finset.mem_biUnion, active, Finset.mem_filter]
    exact ⟨fun ⟨b, hb, hxb⟩ => ⟨b, ⟨hb, ⟨x, hxb⟩⟩, hxb⟩, fun ⟨b, ⟨hb, _⟩, hxb⟩ => ⟨b, hb, hxb⟩⟩
  have hact_ne : active.Nonempty := by
    obtain ⟨x, hxG⟩ := hG.1.2.1
    rw [hact_eq] at hxG
    obtain ⟨b, hb, _⟩ := Finset.mem_biUnion.mp hxG
    exact ⟨b, hb⟩
  -- For any `x ∈ G_b b`, `∑ i ∈ b.1 ∪ b.2, (1 - (k + 1) * v i) * x i = 1`.
  have hlin_one : ∀ b ∈ blocks, ∀ x ∈ G_b b,
      ∑ i ∈ b.1 ∪ b.2, (1 - ((k : ℝ) + 1) * v i) * x i = 1 := by
    intro b hb x hx
    obtain ⟨hxS, h0⟩ := Finset.mem_filter.mp hx
    have hfull : ∑ i : ι, (1 - ((k : ℝ) + 1) * v i) * x i = 1 := by
      have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
      simp only [slackFun, heightFun] at h0
      have hmul : ((k : ℝ) + 1) * (∑ i : ι, v i * x i) + (1 - ∑ i : ι, x i) = 0 := by
        have := congrArg (fun r => ((k : ℝ) + 1) * r) h0
        rw [mul_zero, mul_add, one_mul, mul_div_cancel₀ _ hkpos] at this
        exact this
      have hexp : ∑ i : ι, (1 - ((k : ℝ) + 1) * v i) * x i =
          (∑ i : ι, x i) - ((k : ℝ) + 1) * ∑ i : ι, v i * x i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    calc
      ∑ i ∈ b.1 ∪ b.2, (1 - ((k : ℝ) + 1) * v i) * x i
          = ∑ i : ι, (1 - ((k : ℝ) + 1) * v i) * x i := by
            apply Finset.sum_subset (Finset.subset_univ _)
            intro i _ hi
            rw [hS_supp b hb x hxS i hi, mul_zero]
      _ = 1 := hfull
  -- Induct over nonempty subsets of `active` using `hannerFace_union_of_proj_sep`.
  have hind : ∀ s ⊆ active, s.Nonempty → HannerFace (convexHull ℝ ((s.biUnion G_b : Finset (ι → ℝ)) : Set (ι → ℝ))) := by
    intro s hs hne
    induction hne using Finset.Nonempty.cons_induction with
    | singleton b =>
      rw [Finset.singleton_biUnion]
      have hb := hs (Finset.mem_singleton_self b)
      exact hslice_H b (hact_sub hb) (Finset.mem_filter.mp hb).2
    | cons b s hbn hsn ih =>
      have hb_act : b ∈ active := hs (Finset.mem_cons_self b s)
      have hb : b ∈ blocks := hact_sub hb_act
      have hs_act : s ⊆ active := fun b' hb' => hs (Finset.mem_cons_of_mem hb')
      have hHb := hslice_H b hb (Finset.mem_filter.mp hb_act).2
      have hHs := ih hs_act
      have hcons_eq : (Finset.cons b s hbn).biUnion G_b = G_b b ∪ s.biUnion G_b := by
        ext x; simp
      rw [hcons_eq]
      let p : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
        { toFun := fun x i => if i ∈ b.1 ∪ b.2 then x i else 0
          map_add' := fun x y => by ext i; simp only [Pi.add_apply]; split <;> ring
          map_smul' := fun r x => by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split <;> ring }
      let ℓ : (ι → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x => ∑ i ∈ b.1 ∪ b.2, (1 - ((k : ℝ) + 1) * v i) * x i
          map_add' := fun x y => by
            simp only [Pi.add_apply, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          map_smul' := fun r x => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring }
      convert hannerFace_union_of_proj_sep hHb hHs p ℓ ?_ ?_ ?_ ?_
      · intro x hx
        ext i
        change (if i ∈ b.1 ∪ b.2 then x i else 0) = x i
        split_ifs with hi
        · rfl
        · exact (hS_supp b hb x (Finset.mem_filter.mp hx).1 i hi).symm
      · intro x hx
        obtain ⟨b', hb's, hxb'⟩ := Finset.mem_biUnion.mp hx
        have hne : b ≠ b' := fun h => hbn (h ▸ hb's)
        have hb' : b' ∈ blocks := hact_sub (hs_act hb's)
        ext i
        change (if i ∈ b.1 ∪ b.2 then x i else 0) = 0
        split_ifs with hi
        · exact hS_supp b' hb' x (Finset.mem_filter.mp hxb').1 i
            (Finset.disjoint_left.mp (hdisj b hb b' hb' hne) hi)
        · rfl
      · intro x hx
        exact hlin_one b hb x hx
      · intro x hx
        obtain ⟨b', hb's, hxb'⟩ := Finset.mem_biUnion.mp hx
        have hne : b ≠ b' := fun h => hbn (h ▸ hb's)
        have hb' : b' ∈ blocks := hact_sub (hs_act hb's)
        change ∑ i ∈ b.1 ∪ b.2, (1 - ((k : ℝ) + 1) * v i) * x i = 0
        apply Finset.sum_eq_zero
        intro i hi
        rw [hS_supp b' hb' x (Finset.mem_filter.mp hxb').1 i
          (Finset.disjoint_left.mp (hdisj b hb b' hb' hne) hi), mul_zero]
  rw [hact_eq]
  exact hind active (Finset.Subset.refl _) hact_ne

/-- Complete sufficiency for block-core families (valid for all `k ≥ 2`): every block-core model
is a `MinimalFailure` with `FailedSimplexFacet` `baseFinset ι` and exact individual and
simultaneous linear extension cost `k`. -/
theorem coreBlockFamily_sufficient {k : ℕ} {Z : Finset (Finset ι)}
    (hk : 2 ≤ k) (h : IsCoreBlockFamily k Z) :
    MinimalFailure (modelFinset Z) ∧
    FailedSimplexFacet (modelFinset Z) (baseFinset ι) ∧
    (∀ a : ℝ, ((polytope (modelFinset Z)).LiftBound (modelFinset Z) (baseFinset ι) a ↔ (k : ℝ) ≤ a) ∧
      ((polytope (modelFinset Z)).LinearLiftBound (modelFinset Z) (baseFinset ι) a ↔ (k : ℝ) ≤ a)) := by
  obtain ⟨hne_i, hZne, hcard, _, hdisj⟩ := h.basic (by omega)
  have : Nonempty ι := hne_i
  have hv : vertices (modelFinset Z) = modelFinset Z := model_vertices hcard
  have ht : (polytope (modelFinset Z)).TwoLevel (modelFinset Z) := coreBlockFamily_twoLevel hk h
  have hf : (polytope (modelFinset Z)).MaxFace (baseFinset ι) (modelFinset Z) :=
    model_base_maxFace hZne hcard
  have hcosts := model_base_costs (by omega : 1 ≤ k) hcard ht hdisj
  have hnot1 : ¬ (polytope (modelFinset Z)).LiftBound (modelFinset Z) (baseFinset ι) 1 := by
    rw [(hcosts 1).1]
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hnotH : ¬ HannerFace (convexHull ℝ (modelFinset Z : Set (ι → ℝ))) := fun hH => by
    have huc := hH.unit_cost (P := modelFinset Z) (by rw [hv]) hf
    exact hnot1 huc
  have hproper : ∀ T, (polytope (modelFinset Z)).Ex T (vertices (modelFinset Z)) →
      T ⊂ vertices (modelFinset Z) → HannerFace (convexHull ℝ (T : Set (ι → ℝ))) :=
    proper_hanner_of_facets (fun G hG => coreBlockFamily_facets_hanner hk h (by rw [hv] at hG; exact hG))
  obtain ⟨i₀⟩ := hne_i
  refine ⟨⟨by rw [hv]; exact ⟨axis i₀, axis_mem_model Z i₀⟩, by rw [hv]; exact ht, hnotH, hproper⟩,
    ⟨by rw [hv]; exact hf, model_base_simplex Z, by rw [hv]; exact hnot1⟩, hcosts⟩

end SufficiencyHighK

section HighKClassification
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Complete classification for `k ≥ 3` on actual polytopes in any finite-dimensional real normed
space `E` (Theorem, Case 1 of `SimplexObstructions.md`). -/
theorem simplex_classification_high_k {P F : Finset E} (hFsub : F ⊆ vertices P) {k : ℕ}
    (hk : 3 ≤ k) :
    (MinimalFailure P ∧ FailedSimplexFacet P F ∧
      ∀ a : ℝ, ((polytope P).LiftBound (vertices P) F a ↔ (k : ℝ) ≤ a) ∧
        ((polytope P).LinearLiftBound (vertices P) F a ↔ (k : ℝ) ≤ a)) ↔
    ∃ Z : Finset (Finset (Fin F.card)),
      IsCoreBlockFamily k Z ∧ MarkedEquiv P F (modelFinset Z) (baseFinset (Fin F.card)) := by
  constructor
  · rintro ⟨hmin, hF, hcostP⟩
    obtain ⟨k', Z, _, hcard, hcov, hdisj, hinter, hmeq, hminM, _, hcostM⟩ :=
      recover_fin_model_of_minimal_simplex hmin hF
    have hkeq : k' = k := by
      have h1 : (k : ℝ) ≤ (k' : ℝ) := ((hcostP k').1).mp (((hcostM k').1).mpr le_rfl)
      have h2 : (k' : ℝ) ≤ (k : ℝ) := ((hcostM k).1).mp (((hcostP k).1).mpr le_rfl)
      exact_mod_cast le_antisymm h2 h1
    subst hkeq
    have htM : (polytope (modelFinset Z)).TwoLevel (modelFinset Z) := by
      have hv := model_vertices hcard
      have ht := hminM.2.1
      rwa [hv] at ht
    exact ⟨Z, high_k_necessary hk hcard hcov hdisj
      (fun A hA B hB hne => by convert hinter A hA B hB hne) htM, hmeq⟩
  · rintro ⟨Z, hcore, hmeq⟩
    obtain ⟨hminM, hFM, hcostM⟩ := coreBlockFamily_sufficient (by omega) hcore
    obtain ⟨_, _, hcard, _, _⟩ := hcore.basic (by omega)
    have hv := model_vertices hcard
    have htr := hmeq.transfer hFsub (hv.symm ▸ base_subset_model Z)
    refine ⟨htr.1.mpr hminM, htr.2.1.mpr hFM, fun a => ?_⟩
    rw [htr.2.2.1 a, htr.2.2.2 a, hv]
    exact hcostM a

end HighKClassification

#print axioms inter_transitive_high_k
#print axioms clique_dichotomy
#print axioms high_k_necessary
#print axioms coreBlockFamily_twoLevel
#print axioms coreBlock_slice_hannerFace
#print axioms coreBlockFamily_facets_hanner
#print axioms coreBlockFamily_sufficient
#print axioms simplex_classification_high_k
end Winter.Neon
