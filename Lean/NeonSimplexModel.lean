import WinterClassification
import WinterFirstSimplex
import WinterHannerJoin
import WinterMinimalHigh

/-!
Core model polytope P(Z) = conv {e_i, -1_Z} for a family Z of k-subsets of a finite
coordinate set, together with affine coordinate decomposition, vertex and base-facet
identifications, pinned-vertex facet test, witness-based two-levelness criterion,
and reusable Hanner-face constructors.
-/
noncomputable section
open scoped Classical Pointwise
open AffineExtension Set
namespace Winter.Neon
open Cloud

section MinimalDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A two-level finite hull failing equality whose every nonempty proper face is a Hanner face. -/
def MinimalFailure (P : Finset E) : Prop :=
  (vertices P).Nonempty ∧ (polytope P).TwoLevel (vertices P) ∧
  ¬ HannerFace (convexHull ℝ (P : Set E)) ∧
  ∀ T, (polytope P).Ex T (vertices P) → T ⊂ vertices P →
    HannerFace (convexHull ℝ (T : Set E))

/-- A distinguished simplex facet that fails unit-bound affine extension. -/
def FailedSimplexFacet (P F : Finset E) : Prop :=
  (polytope P).MaxFace F (vertices P) ∧ F.card = (polytope P).rankV F ∧
  ¬ (polytope P).LiftBound (vertices P) F 1

/-- To show every proper exposed face is a Hanner face, it suffices to check all facets. -/
theorem proper_hanner_of_facets {P : Finset E}
    (hf : ∀ G, (polytope P).MaxFace G (vertices P) → HannerFace (convexHull ℝ (G : Set E))) :
    ∀ T, (polytope P).Ex T (vertices P) → T ⊂ vertices P →
      HannerFace (convexHull ℝ (T : Set E)) := by
  intro T hT hproper
  obtain ⟨G, hG, hTG⟩ := (polytope P).over hT hproper
  have hGH : HannerFace (convexHull ℝ (G : Set E)) := hf G hG
  have hExTG : (polytope P).Ex T G := by
    obtain ⟨_, hn, u, hu, h0, hp⟩ := hT
    exact ⟨hTG, hn, u, hu, h0, fun x hx hnx => hp x (hG.1.1 hx) hnx⟩
  have hExpTG : IsExposed ℝ (convexHull ℝ (G : Set E)) (convexHull ℝ (T : Set E)) :=
    exposed_of_cloud_ex hExTG
  have hExt : ExtendsEffects (convexHull ℝ (T : Set E)) := by
    intro H inst hHT u hu
    have hHG : IsExposed ℝ (convexHull ℝ (G : Set E)) H := exposed_trans hExpTG hHT
    obtain ⟨v, hv, hveq, hvbd⟩ := hGH.extendsEffects H hHG u hu
    exact ⟨v, hv, hveq, fun x hx => hvbd x (hExpTG.subset hx)⟩
  exact (extension_iff_hannerFace ⟨T, rfl⟩
    ((Finset.coe_nonempty.mpr hT.2.1).convexHull (𝕜 := ℝ))).mp hExt

end MinimalDefs

section HannerBuilders
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Join split induced by a linear projection and linear indicator separating two vertex sets. -/
theorem joinSplit_of_proj_sep {S₁ S₂ : Finset E}
    (p : E →ₗ[ℝ] E) (ℓ : E →ₗ[ℝ] ℝ)
    (hp₁ : ∀ x ∈ S₁, p x = x) (hp₂ : ∀ x ∈ S₂, p x = 0)
    (hℓ₁ : ∀ x ∈ S₁, ℓ x = 1) (hℓ₂ : ∀ x ∈ S₂, ℓ x = 0) :
    JoinSplit (convexHull ℝ (S₁ : Set E)) (convexHull ℝ (S₂ : Set E)) := by
  intro u hu
  have ⟨g, c, hgc⟩ := hu
  let v : E → ℝ := fun x => g (p x) + c * ℓ x
  have hv : v ∈ affineSpace E :=
    ⟨g.comp p + c • ℓ, 0, fun x => by simp [v]⟩
  refine ⟨v, hv, affine_agree_hull hv hu ?_, affine_agree_hull hv (affineSpace E).zero_mem ?_⟩
  · intro x hx
    simp only [v, hp₁ x hx, hℓ₁ x hx, mul_one, hgc x]
  · intro x hx
    simp only [v, hp₂ x hx, hℓ₂ x hx, map_zero, mul_zero, add_zero]

/-- Union of two Hanner faces separated by a linear projection and linear indicator is Hanner. -/
theorem hannerFace_union_of_proj_sep {S₁ S₂ : Finset E}
    (h₁ : HannerFace (convexHull ℝ (S₁ : Set E)))
    (h₂ : HannerFace (convexHull ℝ (S₂ : Set E)))
    (p : E →ₗ[ℝ] E) (ℓ : E →ₗ[ℝ] ℝ)
    (hp₁ : ∀ x ∈ S₁, p x = x) (hp₂ : ∀ x ∈ S₂, p x = 0)
    (hℓ₁ : ∀ x ∈ S₁, ℓ x = 1) (hℓ₂ : ∀ x ∈ S₂, ℓ x = 0) :
    HannerFace (convexHull ℝ (↑(S₁ ∪ S₂) : Set E)) := by
  have hj := h₁.join h₂ (joinSplit_of_proj_sep p ℓ hp₁ hp₂ hℓ₁ hℓ₂)
  rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right, ← Finset.coe_union] at hj
  exact hj

/-- Adding a pyramid apex separated by an affine functional preserves `HannerFace`. -/
theorem hannerFace_pyramid {B : Finset E} {x : E}
    (hB : HannerFace (convexHull ℝ (B : Set E)))
    (u : E → ℝ) (hu : u ∈ affineSpace E)
    (hux : u x = 1) (huB : ∀ y ∈ B, u y = 0) :
    HannerFace (convexHull ℝ (↑(insert x B) : Set E)) := by
  have hjs : JoinSplit ({x} : Set E) (convexHull ℝ (B : Set E)) := by
    intro v _
    let w : E → ℝ := (v x) • u
    have hw : w ∈ affineSpace E := (affineSpace E).smul_mem _ hu
    refine ⟨w, hw, ?_, affine_agree_hull hw (affineSpace E).zero_mem ?_⟩
    · intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      simp [w, hux]
    · intro y hy
      simp [w, huB y hy]
  have hj := (HannerFace.singleton x).join hB hjs
  rw [convexHull_convexHull_union_right, Set.singleton_union, ← Finset.coe_insert] at hj
  exact hj

/-- Any nonempty finite set admitting separating affine delta functions forms a Hanner simplex. -/
theorem hannerFace_simplex_of_deltas {T : Finset E} (hT : T.Nonempty)
    (hδ : ∀ x ∈ T, ∃ u ∈ affineSpace E, u x = 1 ∧ ∀ y ∈ T, y ≠ x → u y = 0) :
    HannerFace (convexHull ℝ (T : Set E)) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hcard : T.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [Finset.coe_singleton, convexHull_singleton]
      exact HannerFace.singleton x
    · obtain ⟨x, hx⟩ := hT
      let T' := T.erase x
      have hT'ne : T'.Nonempty := by
        have hpos : 1 < T.card := Nat.lt_of_le_of_ne (Finset.one_le_card.mpr ⟨x, hx⟩) (Ne.symm hcard)
        have : 0 < T'.card := by
          rw [Finset.card_erase_of_mem hx]
          omega
        exact Finset.card_pos.mp this
      have hsub : T' ⊂ T := Finset.erase_ssubset hx
      have hH' : HannerFace (convexHull ℝ (T' : Set E)) :=
        ih T' hsub hT'ne (fun y hy => by
          obtain ⟨u, hu, hu1, hu0⟩ := hδ y (Finset.erase_subset x T hy)
          exact ⟨u, hu, hu1, fun z hz hzy => hu0 z (Finset.erase_subset x T hz) hzy⟩)
      obtain ⟨u, hu, hu1, hu0⟩ := hδ x hx
      have hpyr := hannerFace_pyramid hH' u hu hu1
        (fun y hy => hu0 y (Finset.erase_subset x T hy) (Finset.ne_of_mem_erase hy))
      rwa [Finset.insert_erase hx] at hpyr

/-- A centered cross-polytope whose half-diagonals have dual biorthogonal functionals is Hanner. -/
theorem hanner_cross_of_biorth {α : Type*} {J : Finset α} (hJ : J.Nonempty)
    (w : α → E) (l : α → E →ₗ[ℝ] ℝ)
    (hbi : ∀ i ∈ J, ∀ j ∈ J, l i (w j) = if i = j then 1 else 0) :
    Hanner (convexHull ℝ (⋃ j ∈ J, ({w j, -w j} : Set E))) := by
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton j =>
    simpa using Hanner.segment (w j)
  | cons j s hjs hs ih =>
    have hbi_s : ∀ i ∈ s, ∀ k ∈ s, l i (w k) = if i = k then 1 else 0 :=
      fun i hi k hk => hbi i (Finset.mem_cons_of_mem hi) k (Finset.mem_cons_of_mem hk)
    have hHs := ih hbi_s
    let P : Set E := convexHull ℝ ({w j, -w j} : Set E)
    let Q : Set E := convexHull ℝ (⋃ k ∈ s, ({w k, -w k} : Set E))
    have hP : Hanner P := Hanner.segment (w j)
    have hQsub : Q ⊆ LinearMap.ker (l j) := by
      refine convexHull_min ?_ (LinearMap.ker (l j)).convex
      intro z hz
      simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      obtain ⟨k, hk, rfl | rfl⟩ := hz
      · have hne : j ≠ k := fun h => hjs (h ▸ hk)
        change l j (w k) = 0
        rw [hbi j (Finset.mem_cons_self j s) k (Finset.mem_cons_of_mem hk), if_neg hne]
      · have hne : j ≠ k := fun h => hjs (h ▸ hk)
        change l j (-w k) = 0
        rw [map_neg,
          hbi j (Finset.mem_cons_self j s) k (Finset.mem_cons_of_mem hk), if_neg hne, neg_zero]
    have hPsub : P ⊆ Submodule.span ℝ ({w j} : Set E) := by
      refine convexHull_min ?_ (Submodule.span ℝ ({w j} : Set E)).convex
      intro z hz
      rcases hz with rfl | rfl
      · exact Submodule.subset_span (Set.mem_singleton _)
      · exact (Submodule.span ℝ _).neg_mem (Submodule.subset_span (Set.mem_singleton _))
    have hdisj : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q) := by
      rw [Submodule.disjoint_def]
      intro z hzP hzQ
      have hz1 : z ∈ Submodule.span ℝ ({w j} : Set E) :=
        Submodule.span_le.mpr hPsub hzP
      have hz2 : l j z = 0 :=
        LinearMap.mem_ker.mp (Submodule.span_le.mpr hQsub hzQ)
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz1
      rw [map_smul, smul_eq_mul,
        hbi j (Finset.mem_cons_self j s) j (Finset.mem_cons_self j s), if_pos rfl, mul_one] at hz2
      simp [hz2]
    have hfree := Hanner.free hP hHs hdisj
    have heq : convexHull ℝ (P ∪ Q) =
        convexHull ℝ (⋃ k ∈ Finset.cons j s hjs, ({w k, -w k} : Set E)) := by
      rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right]
      congr 1
      ext z
      simp
    rwa [heq] at hfree

/-- Translated cross-polytope `{c + w j, c - w j | j ∈ J}` is a `HannerFace`. -/
theorem hannerFace_cross_of_biorth [FiniteDimensional ℝ E] {α : Type*} {J : Finset α} (hJ : J.Nonempty)
    (c : E) (w : α → E) (l : α → E →ₗ[ℝ] ℝ)
    (hbi : ∀ i ∈ J, ∀ j ∈ J, l i (w j) = if i = j then 1 else 0) :
    HannerFace (convexHull ℝ (↑(J.image (fun j => c + w j) ∪ J.image (fun j => c - w j)) : Set E)) := by
  have hH := HannerFace.of_hanner (hanner_cross_of_biorth hJ w l hbi)
  let tr : E ≃ᵃ[ℝ] E := AffineEquiv.constVAdd ℝ E c
  have himg := hH.affine_image tr.toAffineMap tr.symm.toAffineMap (fun x _ => tr.symm_apply_apply x)
  rw [AffineMap.image_convexHull] at himg
  convert himg using 2
  ext z
  simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe,
    Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨w j, ⟨j, hj, Or.inl rfl⟩, by simp [tr]⟩
    · exact ⟨-w j, ⟨j, hj, Or.inr rfl⟩, by simp [tr, sub_eq_add_neg]⟩
  · rintro ⟨y, ⟨j, hj, rfl | rfl⟩, rfl⟩
    · exact Or.inl ⟨j, hj, by simp [tr]⟩
    · exact Or.inr ⟨j, hj, by simp [tr, sub_eq_add_neg]⟩

end HannerBuilders

section ModelPolytope
variable {ι : Type*}

/-- Standard coordinate unit vector `e_i` in `ι → ℝ`. -/
def axis (i : ι) : ι → ℝ := fun j => if j = i then 1 else 0

/-- Negative indicator vector `-1_A` in `ι → ℝ`. -/
def negInd (A : Finset ι) : ι → ℝ := fun j => if j ∈ A then -1 else 0

theorem axis_injective : Function.Injective (axis (ι := ι)) := by
  intro i j h
  by_contra hne
  have := congrFun h i
  simp [axis, hne] at this

theorem negInd_injective : Function.Injective (negInd (ι := ι)) := by
  intro A B h
  ext i
  have hi := congrFun h i
  unfold negInd at hi
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB] at hi ⊢

variable [Fintype ι]

/-- Distinguished simplex facet `conv {e_i}`. -/
def baseFinset (ι : Type*) [Fintype ι] : Finset (ι → ℝ) :=
  Finset.univ.image axis

/-- Model vertex set `{e_i : i ∈ ι} ∪ {-1_A : A ∈ Z}` in `ι → ℝ`. -/
def modelFinset (Z : Finset (Finset ι)) : Finset (ι → ℝ) :=
  baseFinset ι ∪ Z.image negInd

/-- Height functional `t(x) = (1 - ∑ x_i) / (k + 1)`. -/
def heightFun (k : ℕ) : (ι → ℝ) → ℝ :=
  fun x => (1 - ∑ i : ι, x i) / ((k : ℝ) + 1)

/-- Canonical barycentric lift `r_i(x) = x_i + t(x)`. -/
def baryFun (k : ℕ) (i : ι) : (ι → ℝ) → ℝ :=
  fun x => x i + heightFun k x

/-- General affine functional in `(a, b)` coordinates: `∑ a_i x_i + b * t(x)`. -/
def slackFun (k : ℕ) (a : ι → ℝ) (b : ℝ) : (ι → ℝ) → ℝ :=
  fun x => (∑ i : ι, a i * x i) + b * heightFun k x

/-- Fractional relaxation polytope `B(Z) = {a ≥ 0 : ∀ A ∈ Z, ∑_{i ∈ A} a_i ≤ 1}`. -/
def polyB (Z : Finset (Finset ι)) : Set (ι → ℝ) :=
  {a | (∀ i, 0 ≤ a i) ∧ ∀ A ∈ Z, ∑ i ∈ A, a i ≤ 1}

/-- A nonzero point of `B(Z)` uniquely pinned by its zero coordinates and tight sets. -/
def Pinned (Z : Finset (Finset ι)) (a : ι → ℝ) : Prop :=
  a ∈ polyB Z ∧ (∃ i, a i ≠ 0) ∧
    ∀ d : ι → ℝ, (∀ i, a i = 0 → d i = 0) →
      (∀ A ∈ Z, ∑ i ∈ A, a i = 1 → ∑ i ∈ A, d i = 0) → ∀ i, d i = 0

theorem axis_mem_base (i : ι) : axis i ∈ baseFinset ι :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

theorem axis_mem_model (Z : Finset (Finset ι)) (i : ι) : axis i ∈ modelFinset Z :=
  Finset.mem_union_left _ (axis_mem_base i)

theorem negInd_mem_model {Z : Finset (Finset ι)} {A : Finset ι} (hA : A ∈ Z) :
    negInd A ∈ modelFinset Z :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨A, hA, rfl⟩)

theorem base_subset_model (Z : Finset (Finset ι)) : baseFinset ι ⊆ modelFinset Z :=
  Finset.subset_union_left

theorem coord_mem_affineSpace (i : ι) :
    (fun x : ι → ℝ => x i) ∈ affineSpace (ι → ℝ) :=
  ⟨LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i, 0, fun _ => (add_zero _).symm⟩

theorem heightFun_mem_affineSpace (k : ℕ) :
    heightFun (ι := ι) k ∈ affineSpace (ι → ℝ) := by
  refine ⟨(-(1 / ((k : ℝ) + 1))) • ∑ i : ι, LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i,
    1 / ((k : ℝ) + 1), fun x => ?_⟩
  simp only [heightFun, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul]
  ring

theorem baryFun_mem_affineSpace (k : ℕ) (i : ι) :
    baryFun (ι := ι) k i ∈ affineSpace (ι → ℝ) :=
  (affineSpace _).add_mem (coord_mem_affineSpace i) (heightFun_mem_affineSpace k)

theorem slackFun_mem_affineSpace (k : ℕ) (a : ι → ℝ) (b : ℝ) :
    slackFun k a b ∈ affineSpace (ι → ℝ) := by
  have h1 : (fun x : ι → ℝ => ∑ i : ι, a i * x i) ∈ affineSpace (ι → ℝ) := by
    have hs := (affineSpace (ι → ℝ)).sum_mem (t := Finset.univ)
      (fun i _ => (affineSpace (ι → ℝ)).smul_mem (a i) (coord_mem_affineSpace i))
    convert hs using 1
    ext x
    simp [Finset.sum_apply]
  have h2 : (fun x : ι → ℝ => b * heightFun k x) ∈ affineSpace (ι → ℝ) :=
    (affineSpace (ι → ℝ)).smul_mem b (heightFun_mem_affineSpace k)
  exact (affineSpace (ι → ℝ)).add_mem h1 h2

@[simp] theorem sum_axis (i : ι) : ∑ j : ι, axis i j = 1 := by
  simp [axis]

theorem sum_negInd (A : Finset ι) : ∑ j : ι, negInd A j = -(A.card : ℝ) := by
  have h : ∀ j : ι, negInd A j = if j ∈ A then (-1 : ℝ) else 0 := fun _ => rfl
  simp [h]

@[simp] theorem heightFun_axis (k : ℕ) (i : ι) : heightFun k (axis i) = 0 := by
  simp [heightFun]

theorem heightFun_negInd (k : ℕ) {A : Finset ι} (hA : A.card = k) :
    heightFun k (negInd A) = 1 := by
  have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [heightFun, sum_negInd, hA]
  field_simp
  ring

@[simp] theorem baryFun_axis (k : ℕ) (i j : ι) :
    baryFun k i (axis j) = if i = j then 1 else 0 := by
  simp [baryFun, axis]

theorem baryFun_negInd (k : ℕ) (i : ι) {A : Finset ι} (hA : A.card = k) :
    baryFun k i (negInd A) = if i ∈ A then 0 else 1 := by
  rw [baryFun, heightFun_negInd k hA]
  unfold negInd
  split <;> norm_num

@[simp] theorem slackFun_axis (k : ℕ) (a : ι → ℝ) (b : ℝ) (i : ι) :
    slackFun k a b (axis i) = a i := by
  simp [slackFun, axis]

theorem slackFun_negInd (k : ℕ) (a : ι → ℝ) (b : ℝ) {A : Finset ι} (hA : A.card = k) :
    slackFun k a b (negInd A) = b - ∑ i ∈ A, a i := by
  rw [slackFun, heightFun_negInd k hA, mul_one]
  have hsum : ∑ i : ι, a i * negInd A i = -∑ i ∈ A, a i := by
    calc
      ∑ i : ι, a i * negInd A i
          = ∑ i : ι, if i ∈ A then -a i else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            unfold negInd
            split <;> ring
      _ = ∑ i ∈ A, (-a i) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = -∑ i ∈ A, a i := Finset.sum_neg_distrib a
  rw [hsum]
  ring

/-- Global canonical decomposition of every affine functional on `ι → ℝ`. -/
theorem affine_decomp {u : (ι → ℝ) → ℝ} (hu : u ∈ affineSpace (ι → ℝ)) (k : ℕ) :
    ∃ a : ι → ℝ, ∃ b : ℝ, ∀ x : ι → ℝ, u x = slackFun k a b x := by
  obtain ⟨l, c, hlc⟩ := hu
  refine ⟨fun i => l (axis i) + c, ((k : ℝ) + 1) * c, fun x => ?_⟩
  have hx : x = ∑ i : ι, x i • axis i := by
    ext j
    simp [Finset.sum_apply, axis]
  have hlx : l x = ∑ i : ι, l (axis i) * x i := by
    conv_lhs => rw [hx]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [hlc x, hlx, slackFun, heightFun]
  have h1 : ∑ i : ι, (l (axis i) + c) * x i =
      (∑ i : ι, l (axis i) * x i) + c * ∑ i : ι, x i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h1]
  field_simp
  ring

theorem mem_modelFinset_iff {Z : Finset (Finset ι)} {x : ι → ℝ} :
    x ∈ modelFinset Z ↔ (∃ i : ι, x = axis i) ∨ (∃ A ∈ Z, x = negInd A) := by
  simp only [modelFinset, baseFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨A, hA, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨A, hA, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨A, hA, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨A, hA, rfl⟩

theorem negInd_notMem_base {k : ℕ} {A : Finset ι} (hA : A.card = k) :
    negInd A ∉ baseFinset ι := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  have hh := congrArg (heightFun k) hi
  rw [heightFun_axis, heightFun_negInd k hA] at hh
  exact zero_ne_one hh

theorem mem_model_sdiff_base_iff {Z : Finset (Finset ι)} {k : ℕ}
    (hcard : ∀ A ∈ Z, A.card = k) {x : ι → ℝ} :
    x ∈ modelFinset Z \ baseFinset ι ↔ ∃ A ∈ Z, x = negInd A := by
  rw [Finset.mem_sdiff, mem_modelFinset_iff]
  constructor
  · rintro ⟨(⟨i, rfl⟩ | ⟨A, hA, rfl⟩), hnb⟩
    · exact (hnb (axis_mem_base i)).elim
    · exact ⟨A, hA, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨Or.inr ⟨A, hA, rfl⟩, negInd_notMem_base (hcard A hA)⟩

/-- Every displayed generator `e_i` and `-1_A` is a genuine extreme point of `P(Z)`. -/
theorem model_vertices {Z : Finset (Finset ι)} {k : ℕ}
    (hcard : ∀ A ∈ Z, A.card = k) :
    vertices (modelFinset Z) = modelFinset Z := by
  ext x
  rw [mem_vertices]
  refine ⟨fun h => extremePoints_convexHull_subset h, fun hx => ?_⟩
  refine ⟨subset_convexHull ℝ _ hx, ?_⟩
  rintro y hy z hz ⟨a, b, ha, hb, hab, heq⟩
  have hbin_t : ∀ w ∈ modelFinset Z, heightFun k w = 0 ∨ heightFun k w = 1 := by
    intro w hw
    rcases mem_modelFinset_iff.mp hw with ⟨i, rfl⟩ | ⟨A, hA, rfl⟩
    · exact Or.inl (heightFun_axis k i)
    · exact Or.inr (heightFun_negInd k (hcard A hA))
  have hbin_r : ∀ i : ι, ∀ w ∈ modelFinset Z, baryFun k i w = 0 ∨ baryFun k i w = 1 := by
    intro i w hw
    rcases mem_modelFinset_iff.mp hw with ⟨j, rfl⟩ | ⟨A, hA, rfl⟩
    · rw [baryFun_axis]; split <;> simp
    · rw [baryFun_negInd k i (hcard A hA)]; split <;> simp
  have pin_binary : ∀ u ∈ affineSpace (ι → ℝ),
      (∀ w ∈ modelFinset Z, u w = 0 ∨ u w = 1) → u y = u x := by
    intro u hu hbin
    have heff : Effect (modelFinset Z) u := fun w hw => by
      rcases hbin w hw with h | h <;> simp [h]
    have hh := (effect_on_hull hu).mp heff
    have h1 := hh y hy
    have h2 := hh z hz
    obtain ⟨l, c, hlc⟩ := hu
    have hcomb : a * u y + b * u z = u x := by
      rw [← heq, hlc (a • y + b • z), hlc y, hlc z, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul]
      linear_combination c * hab
    rcases hbin x hx with h | h
    · have ha0 : a * u y = 0 := by
        linarith [mul_nonneg ha.le h1.1, mul_nonneg hb.le h2.1]
      exact ((mul_eq_zero.mp ha0).resolve_left ha.ne').trans h.symm
    · have ha1 : a * (1 - u y) = 0 := by
        linarith [mul_nonneg ha.le (sub_nonneg.mpr h1.2), mul_nonneg hb.le (sub_nonneg.mpr h2.2)]
      exact (sub_eq_zero.mp ((mul_eq_zero.mp ha1).resolve_left ha.ne')).symm.trans h.symm
  have hty : heightFun k y = heightFun k x :=
    pin_binary (heightFun k) (heightFun_mem_affineSpace k) hbin_t
  ext i
  have hry : baryFun k i y = baryFun k i x :=
    pin_binary (baryFun k i) (baryFun_mem_affineSpace k i) (hbin_r i)
  simp only [baryFun] at hry
  linarith

/-- The bottom simplex `baseFinset ι` is a facet of `modelFinset Z`. -/
theorem model_base_maxFace [Nonempty ι] {Z : Finset (Finset ι)} {k : ℕ}
    (hZ : Z.Nonempty) (hcard : ∀ A ∈ Z, A.card = k) :
    (polytope (modelFinset Z)).MaxFace (baseFinset ι) (modelFinset Z) := by
  have hex : (polytope (modelFinset Z)).Ex (baseFinset ι) (modelFinset Z) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨base_subset_model Z, ⟨axis i₀, axis_mem_base i₀⟩,
      heightFun k, heightFun_mem_affineSpace k, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact heightFun_axis k i
    · intro x hx hnb
      obtain ⟨A, hA, rfl⟩ := (mem_model_sdiff_base_iff hcard).mp (Finset.mem_sdiff.mpr ⟨hx, hnb⟩)
      rw [heightFun_negInd k (hcard A hA)]
      exact zero_lt_one
  obtain ⟨A₀, hA₀⟩ := hZ
  refine ⟨hex, ⟨base_subset_model Z, fun hsub =>
    negInd_notMem_base (hcard A₀ hA₀) (hsub (negInd_mem_model hA₀))⟩, ?_⟩
  rintro G ⟨hGsub, _, u, hu, hu0, hupos⟩ hbase hproper x hx
  by_contra hnb
  obtain ⟨a, b, hdeq⟩ := affine_decomp hu k
  have ha0 : ∀ i : ι, a i = 0 := fun i => by
    have := hu0 (axis i) (hbase (axis_mem_base i))
    rwa [hdeq, slackFun_axis] at this
  obtain ⟨A, hA, rfl⟩ := (mem_model_sdiff_base_iff hcard).mp
    (Finset.mem_sdiff.mpr ⟨hGsub hx, hnb⟩)
  have hb0 : b = 0 := by
    have := hu0 (negInd A) hx
    rw [hdeq, slackFun_negInd k a b (hcard A hA)] at this
    simp [ha0] at this
    exact this
  apply hproper.2
  intro z hz
  rcases mem_modelFinset_iff.mp hz with ⟨i, rfl⟩ | ⟨B, hB, rfl⟩
  · exact hbase (axis_mem_base i)
  · by_contra hzG
    have hp := hupos (negInd B) hz hzG
    rw [hdeq, slackFun_negInd k a b (hcard B hB)] at hp
    simp [ha0, hb0] at hp

/-- The bottom facet `baseFinset ι` is a simplex of rank `|ι|`. -/
theorem model_base_simplex (Z : Finset (Finset ι)) :
    (baseFinset ι).card = (polytope (modelFinset Z)).rankV (baseFinset ι) := by
  have htop : (polytope (modelFinset Z)).Space (baseFinset ι) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    let u : (ι → ℝ) → ℝ := fun x => ∑ i : ι, f ⟨axis i, axis_mem_base i⟩ * x i
    have hu : u ∈ (polytope (modelFinset Z)).V := by
      change u ∈ affineSpace (ι → ℝ)
      have hs := (affineSpace (ι → ℝ)).sum_mem (t := Finset.univ)
        (fun i _ => (affineSpace (ι → ℝ)).smul_mem (f ⟨axis i, axis_mem_base i⟩)
          (coord_mem_affineSpace i))
      convert hs using 1
      ext x
      simp [u, Finset.sum_apply]
    refine ⟨⟨u, hu⟩, ?_⟩
    ext ⟨y, hy⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    change ∑ i : ι, f ⟨axis i, axis_mem_base i⟩ * axis j i = f ⟨axis j, axis_mem_base j⟩
    simp [axis]
  rw [Cloud.rankV, htop, finrank_top, Module.finrank_pi, Fintype.card_coe]

/-- Canonical binary barycentric lifts on `modelFinset Z`. -/
def modelBary (k : ℕ) (x : ι → ℝ) : (ι → ℝ) → ℝ :=
  if h : ∃ i : ι, x = axis i then baryFun k (Classical.choose h) else 0

@[simp] theorem modelBary_axis (k : ℕ) (i : ι) : modelBary k (axis i) = baryFun k i := by
  have h : ∃ j : ι, axis i = axis j := ⟨i, rfl⟩
  rw [modelBary, dif_pos h]
  have heq : i = Classical.choose h := axis_injective (Classical.choose_spec h)
  rw [← heq]

theorem model_barycentric {Z : Finset (Finset ι)} {k : ℕ}
    (hcard : ∀ A ∈ Z, A.card = k) :
    (polytope (modelFinset Z)).BinaryBarycentric (modelFinset Z) (baseFinset ι) (modelBary k) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  rw [modelBary_axis]
  refine ⟨baryFun_mem_affineSpace k i, ?_, ?_⟩
  · intro z hz
    rcases mem_modelFinset_iff.mp hz with ⟨j, rfl⟩ | ⟨A, hA, rfl⟩
    · rw [baryFun_axis]; split <;> simp
    · rw [baryFun_negInd k i (hcard A hA)]; split <;> simp
  · intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    rw [baryFun_axis, axis_injective.eq_iff]

theorem model_zeroSet_negInd {k : ℕ}
    {A : Finset ι} (hA : A.card = k) :
    zeroSet (baseFinset ι) (modelBary k) (negInd A) = A.image axis := by
  ext x
  simp only [zeroSet, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hx, h0⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [modelBary_axis, baryFun_negInd k i hA] at h0
    refine ⟨i, ?_, rfl⟩
    by_contra hni
    simp [hni] at h0
  · rintro ⟨i, hi, rfl⟩
    refine ⟨axis_mem_base i, ?_⟩
    rw [modelBary_axis, baryFun_negInd k i hA, if_pos hi]

/-- A pinned nonzero vector of `B(Z)` defines a genuine facet of `P(Z)`. -/
theorem model_facet_of_pinned {Z : Finset (Finset ι)} {k : ℕ}
    (hcard : ∀ A ∈ Z, A.card = k) (hcov : ∀ i : ι, ∃ A ∈ Z, i ∈ A)
    {a : ι → ℝ} (hpin : Pinned Z a) :
    (polytope (modelFinset Z)).MaxFace
      ((modelFinset Z).filter fun x => slackFun k a 1 x = 0) (modelFinset Z) := by
  obtain ⟨⟨ha_nn, ha_le⟩, ⟨i₀, hi₀⟩, huniq⟩ := hpin
  let G := (modelFinset Z).filter fun x => slackFun k a 1 x = 0
  have htight : ∃ A ∈ Z, ∑ i ∈ A, a i = 1 := by
    by_contra hnone
    push Not at hnone
    have hall := huniq a (fun i hi => hi) (fun A hA heq => (hnone A hA heq).elim)
    exact hi₀ (hall i₀)
  obtain ⟨A₀, hA₀, hA₀tight⟩ := htight
  have hnn : ∀ x ∈ modelFinset Z, 0 ≤ slackFun k a 1 x := by
    intro x hx
    rcases mem_modelFinset_iff.mp hx with ⟨i, rfl⟩ | ⟨A, hA, rfl⟩
    · rw [slackFun_axis]; exact ha_nn i
    · rw [slackFun_negInd k a 1 (hcard A hA)]; linarith [ha_le A hA]
  have hA₀G : negInd A₀ ∈ G := by
    refine Finset.mem_filter.mpr ⟨negInd_mem_model hA₀, ?_⟩
    rw [slackFun_negInd k a 1 (hcard A₀ hA₀), hA₀tight, sub_self]
  have hExG : (polytope (modelFinset Z)).Ex G (modelFinset Z) :=
    (polytope (modelFinset Z)).zeros (slackFun_mem_affineSpace k a 1) hnn
      (negInd_mem_model hA₀) (Finset.mem_filter.mp hA₀G).2
  have hi₀nG : axis i₀ ∉ G := by
    intro hm
    have h0 := (Finset.mem_filter.mp hm).2
    rw [slackFun_axis] at h0
    exact hi₀ h0
  refine ⟨hExG, ⟨Finset.filter_subset _ _, fun hsub => hi₀nG (hsub (axis_mem_model Z i₀))⟩, ?_⟩
  rintro H ⟨hHsub, _, v, hv, hv0, hvpos⟩ hGH hproper x hx
  obtain ⟨d, e, hdeq⟩ := affine_decomp hv k
  have hv_nn : ∀ z ∈ modelFinset Z, 0 ≤ v z := fun z hz =>
    if hzH : z ∈ H then (hv0 z hzH).ge else (hvpos z hz hzH).le
  have hd_nn : ∀ i : ι, 0 ≤ d i := fun i => by
    have := hv_nn (axis i) (axis_mem_model Z i)
    rwa [hdeq, slackFun_axis] at this
  have hd_le : ∀ A ∈ Z, ∑ i ∈ A, d i ≤ e := fun A hA => by
    have := hv_nn (negInd A) (negInd_mem_model hA)
    rw [hdeq, slackFun_negInd k d e (hcard A hA)] at this
    linarith
  have he_pos : 0 < e := by
    by_contra hle
    push Not at hle
    have hd0 : ∀ i : ι, d i = 0 := by
      intro i
      obtain ⟨A, hA, hiA⟩ := hcov i
      have h1 : d i ≤ ∑ j ∈ A, d j := Finset.single_le_sum (fun j _ => hd_nn j) hiA
      linarith [hd_nn i, hd_le A hA]
    have he0 : e = 0 := by
      have := hd_le A₀ hA₀
      simp [hd0] at this
      linarith
    obtain ⟨z, hz⟩ := Finset.sdiff_nonempty.mpr hproper.2
    obtain ⟨hzS, hzH⟩ := Finset.mem_sdiff.mp hz
    have hp := hvpos z hzS hzH
    rw [hdeq] at hp
    rcases mem_modelFinset_iff.mp hzS with ⟨i, rfl⟩ | ⟨A, hA, rfl⟩
    · rw [slackFun_axis, hd0 i] at hp; exact lt_irrefl 0 hp
    · rw [slackFun_negInd k d e (hcard A hA)] at hp; simp [hd0, he0] at hp
  have hde_eq : ∀ i : ι, d i / e - a i = 0 := by
    apply huniq (fun i => d i / e - a i)
    · intro i hai
      have hiG : axis i ∈ G := by
        refine Finset.mem_filter.mpr ⟨axis_mem_model Z i, ?_⟩
        rw [slackFun_axis]; exact hai
      have hvi := hv0 (axis i) (hGH hiG)
      rw [hdeq, slackFun_axis] at hvi
      simp [hvi, hai]
    · intro A hA hAt
      have hAG : negInd A ∈ G := by
        refine Finset.mem_filter.mpr ⟨negInd_mem_model hA, ?_⟩
        rw [slackFun_negInd k a 1 (hcard A hA), hAt, sub_self]
      have hvA := hv0 (negInd A) (hGH hAG)
      rw [hdeq, slackFun_negInd k d e (hcard A hA)] at hvA
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, hAt]
      have : ∑ i ∈ A, d i = e := by linarith
      rw [this, div_self he_pos.ne', sub_self]
  have hdi : ∀ i : ι, d i = e * a i := fun i => by
    have h0 := sub_eq_zero.mp (hde_eq i)
    exact (div_eq_iff he_pos.ne').mp h0 |>.trans (mul_comm (a i) e)
  have hv_eq : ∀ z, v z = e * slackFun k a 1 z := by
    intro z
    rw [hdeq, slackFun, slackFun]
    simp only [hdi, mul_assoc, ← Finset.mul_sum]
    ring
  refine Finset.mem_filter.mpr ⟨hHsub hx, ?_⟩
  have hvx := hv0 x hx
  rw [hv_eq x] at hvx
  exact (mul_eq_zero.mp hvx).resolve_left he_pos.ne'

/-- On a two-level model polytope, every pinned point of `B(Z)` has constant nonzero slack values. -/
theorem model_pinned_constant_of_twoLevel {Z : Finset (Finset ι)} {k : ℕ}
    (hcard : ∀ A ∈ Z, A.card = k) (hcov : ∀ i : ι, ∃ A ∈ Z, i ∈ A)
    (ht : (polytope (modelFinset Z)).TwoLevel (modelFinset Z))
    {a : ι → ℝ} (hpin : Pinned Z a) :
    ∃ c : ℝ, 0 < c ∧ (∀ i : ι, a i = 0 ∨ a i = c) ∧
      ∀ A ∈ Z, 1 - ∑ i ∈ A, a i = 0 ∨ 1 - ∑ i ∈ A, a i = c := by
  let G := (modelFinset Z).filter fun x => slackFun k a 1 x = 0
  have hmax := model_facet_of_pinned hcard hcov hpin
  obtain ⟨w, hw, hw0, hw1⟩ := ht hmax
  obtain ⟨r, hr⟩ := (polytope (modelFinset Z)).proportional hmax hw hw0
  obtain ⟨c, hc⟩ := (polytope (modelFinset Z)).proportional hmax (slackFun_mem_affineSpace k a 1)
    (fun z hz => (Finset.mem_filter.mp hz).2)
  obtain ⟨i₀, hi₀⟩ := hpin.2.1
  have hi₀nG : axis i₀ ∉ G := by
    intro hm
    have h0 := (Finset.mem_filter.mp hm).2
    rw [slackFun_axis] at h0
    exact hi₀ h0
  have hpos_i₀ : 0 < slackFun k a 1 (axis i₀) := by
    rw [slackFun_axis]
    exact (hpin.1.1 i₀).lt_of_ne (Ne.symm hi₀)
  have hsl_pos : 0 < (polytope (modelFinset Z)).slack G (modelFinset Z) (axis i₀) :=
    ((polytope (modelFinset Z)).sl hmax).2.2 _ (axis_mem_model Z i₀) hi₀nG
  have hr_ne : r ≠ 0 := by
    intro hr0
    have h1 := hw1 _ (axis_mem_model Z i₀) hi₀nG
    have h2 := hr _ (axis_mem_model Z i₀)
    rw [hr0, zero_mul] at h2
    linarith
  have hcr : ∀ z ∈ modelFinset Z, slackFun k a 1 z = (c / r) * w z := by
    intro z hz
    rw [hc z hz, hr z hz]
    field_simp
  have hval : 0 < c / r := by
    have h1 := hcr _ (axis_mem_model Z i₀)
    rw [hw1 _ (axis_mem_model Z i₀) hi₀nG, mul_one] at h1
    linarith
  refine ⟨c / r, hval, ?_, ?_⟩
  · intro i
    have h1 := hcr _ (axis_mem_model Z i)
    rw [slackFun_axis] at h1
    by_cases hG : axis i ∈ G
    · left; rw [h1, hw0 _ hG, mul_zero]
    · right; rw [h1, hw1 _ (axis_mem_model Z i) hG, mul_one]
  · intro A hA
    have h1 := hcr _ (negInd_mem_model hA)
    rw [slackFun_negInd k a 1 (hcard A hA)] at h1
    by_cases hG : negInd A ∈ G
    · left; rw [h1, hw0 _ hG, mul_zero]
    · right; rw [h1, hw1 _ (negInd_mem_model hA) hG, mul_one]

/-- Witness criterion for two-levelness of `modelFinset Z`. -/
theorem model_twoLevel_of_witness [Nonempty ι] {Z : Finset (Finset ι)} {k : ℕ}
    (hZ : Z.Nonempty) (hcard : ∀ A ∈ Z, A.card = k) (hcov : ∀ i : ι, ∃ A ∈ Z, i ∈ A)
    (hwit : ∀ a ∈ polyB Z, (∃ i : ι, a i ≠ 0) →
      ∃ w ∈ affineSpace (ι → ℝ),
        (∀ x ∈ modelFinset Z, w x = 0 ∨ w x = 1) ∧
        (∃ x ∈ modelFinset Z, w x = 1) ∧
        (∀ x ∈ modelFinset Z, slackFun k a 1 x = 0 → w x = 0)) :
    (polytope (modelFinset Z)).TwoLevel (modelFinset Z) := by
  intro G hG
  by_cases hbase : baseFinset ι ⊆ G
  · have heq : G = baseFinset ι := Finset.Subset.antisymm
      ((model_base_maxFace hZ hcard).2.2 G hG.1 hbase hG.2.1) hbase
    subst heq
    refine ⟨heightFun k, heightFun_mem_affineSpace k, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact heightFun_axis k i
    · intro x hx hnb
      obtain ⟨A, hA, rfl⟩ := (mem_model_sdiff_base_iff hcard).mp (Finset.mem_sdiff.mpr ⟨hx, hnb⟩)
      exact heightFun_negInd k (hcard A hA)
  · obtain ⟨u, hu, hu0, hupos⟩ := hG.1.2.2
    obtain ⟨d, e, hdeq⟩ := affine_decomp hu k
    have hunn : ∀ z ∈ modelFinset Z, 0 ≤ u z := fun z hz =>
      if hzG : z ∈ G then (hu0 z hzG).ge else (hupos z hz hzG).le
    have hd_nn : ∀ i : ι, 0 ≤ d i := fun i => by
      have := hunn (axis i) (axis_mem_model Z i)
      rwa [hdeq, slackFun_axis] at this
    have hd_le : ∀ A ∈ Z, ∑ i ∈ A, d i ≤ e := fun A hA => by
      have := hunn (negInd A) (negInd_mem_model hA)
      rw [hdeq, slackFun_negInd k d e (hcard A hA)] at this
      linarith
    obtain ⟨x₀, hx₀⟩ := Finset.sdiff_nonempty.mpr hbase
    obtain ⟨hx₀b, hx₀nG⟩ := Finset.mem_sdiff.mp hx₀
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hx₀b
    have hdi₀ : 0 < d i₀ := by
      have := hupos (axis i₀) (axis_mem_model Z i₀) hx₀nG
      rwa [hdeq, slackFun_axis] at this
    have he_pos : 0 < e := by
      obtain ⟨A, hA, hi₀A⟩ := hcov i₀
      have h1 : d i₀ ≤ ∑ j ∈ A, d j := Finset.single_le_sum (fun j _ => hd_nn j) hi₀A
      linarith [hd_le A hA]
    let a : ι → ℝ := fun i => d i / e
    have haB : a ∈ polyB Z := by
      refine ⟨fun i => div_nonneg (hd_nn i) he_pos.le, fun A hA => ?_⟩
      rw [← Finset.sum_div]
      exact (div_le_one he_pos).mpr (hd_le A hA)
    have hanz : ∃ i : ι, a i ≠ 0 := ⟨i₀, (div_pos hdi₀ he_pos).ne'⟩
    obtain ⟨w, hw, hwbin, ⟨y, hyS, hy1⟩, hwimp⟩ := hwit a haB hanz
    have hscale : ∀ z : ι → ℝ, u z = e * slackFun k a 1 z := by
      intro z
      rw [hdeq, slackFun, slackFun]
      have hsum : ∑ i : ι, d i * z i = e * ∑ i : ι, a i * z i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [a]
        field_simp
      rw [hsum]
      ring
    have hwG : ∀ z ∈ G, w z = 0 := fun z hz => by
      apply hwimp z (hG.1.1 hz)
      have := hu0 z hz
      rw [hscale z] at this
      exact (mul_eq_zero.mp this).resolve_left he_pos.ne'
    have hwnn : ∀ z ∈ modelFinset Z, 0 ≤ w z := fun z hz => by
      rcases hwbin z hz with h | h <;> simp [h]
    obtain ⟨z₀, hz₀⟩ := hG.1.2.1
    have hExW := (polytope (modelFinset Z)).zeros hw hwnn (hG.1.1 hz₀) (hwG z₀ hz₀)
    have hGsubW : G ⊆ (modelFinset Z).filter fun z => w z = 0 :=
      fun z hz => Finset.mem_filter.mpr ⟨hG.1.1 hz, hwG z hz⟩
    have hWproper : (modelFinset Z).filter (fun z => w z = 0) ⊂ modelFinset Z :=
      ⟨Finset.filter_subset _ _, fun hsub =>
        one_ne_zero (hy1.symm.trans (Finset.mem_filter.mp (hsub hyS)).2)⟩
    have hWsubG := hG.2.2 _ hExW hGsubW hWproper
    exact ⟨w, hw, hwG, fun z hz hznG =>
      (hwbin z hz).resolve_left (fun hz0 => hznG (hWsubG (Finset.mem_filter.mpr ⟨hz, hz0⟩)))⟩

/-- Every facet of `baseFinset ι` is a Hanner face (in fact `baseFinset ι` itself is a simplex). -/
theorem hannerFace_baseFinset [Nonempty ι] :
    HannerFace (convexHull ℝ (baseFinset ι : Set (ι → ℝ))) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  apply hannerFace_simplex_of_deltas ⟨axis i₀, axis_mem_base i₀⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨fun z => z i, coord_mem_affineSpace i, by simp [axis], ?_⟩
  intro y hy hne
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  have hij : i ≠ j := fun h => hne (by rw [h])
  simp [axis, hij]

/-- Exact extension costs `LiftBound` and `LinearLiftBound` equal `k` on a two-level model
with a disjoint pair in `Z` (and `k ≥ 1`). -/
theorem model_base_costs [Nonempty ι] {Z : Finset (Finset ι)} {k : ℕ}
    (hk : 1 ≤ k) (hcard : ∀ A ∈ Z, A.card = k)
    (ht : (polytope (modelFinset Z)).TwoLevel (modelFinset Z))
    (hdisj : ∃ A ∈ Z, ∃ B ∈ Z, Disjoint A B) (a : ℝ) :
    ((polytope (modelFinset Z)).LiftBound (modelFinset Z) (baseFinset ι) a ↔ (k : ℝ) ≤ a) ∧
    ((polytope (modelFinset Z)).LinearLiftBound (modelFinset Z) (baseFinset ι) a ↔ (k : ℝ) ≤ a) := by
  obtain ⟨A, hA, B, hB, hAB⟩ := hdisj
  have hZ : Z.Nonempty := ⟨A, hA⟩
  have hf := model_base_maxFace hZ hcard
  have hb := model_barycentric hcard
  have hcardA : (zeroSet (baseFinset ι) (modelBary k) (negInd A)).card = k := by
    rw [model_zeroSet_negInd (hcard A hA), Finset.card_image_of_injective _ axis_injective, hcard A hA]
  have hupper : (k : ℝ) ≤ a →
      (polytope (modelFinset Z)).LinearLiftBound (modelFinset Z) (baseFinset ι) a := by
    intro hka
    have ha1 : (1 : ℝ) ≤ a := le_trans (by exact_mod_cast hk) hka
    exact hb.zero_bound ht hf
      ((@Finset.mem_sdiff _ (Classical.decEq _) _ _ _).mpr
        ⟨negInd_mem_model hA, negInd_notMem_base (hcard A hA)⟩)
      a ha1 (by rwa [hcardA])
  have hlower : (polytope (modelFinset Z)).LiftBound (modelFinset Z) (baseFinset ι) a →
      (k : ℝ) ≤ a := by
    intro hL
    have hcol := ((liftBound_iff_columns ht hf hb a).mp hL).2
      (negInd A) ((@Finset.mem_sdiff _ (Classical.decEq _) _ _ _).mpr
        ⟨negInd_mem_model hA, negInd_notMem_base (hcard A hA)⟩)
      (negInd B) ((@Finset.mem_sdiff _ (Classical.decEq _) _ _ _).mpr
        ⟨negInd_mem_model hB, negInd_notMem_base (hcard B hB)⟩)
    have hdist : columnDist (baseFinset ι) (modelBary k) (negInd A) (negInd B) = k + k := by
      have he : (baseFinset ι).filter
          (fun x => modelBary k x (negInd A) ≠ modelBary k x (negInd B)) =
          (A ∪ B).image axis := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_union]
        constructor
        · rintro ⟨hx, hne⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          rw [modelBary_axis, baryFun_negInd k i (hcard A hA),
            baryFun_negInd k i (hcard B hB)] at hne
          refine ⟨i, ?_, rfl⟩
          by_contra hnor
          push Not at hnor
          simp [hnor.1, hnor.2] at hne
        · rintro ⟨i, hiA | hiB, rfl⟩
          · refine ⟨axis_mem_base i, ?_⟩
            have hniB : i ∉ B := Finset.disjoint_left.mp hAB hiA
            rw [modelBary_axis, baryFun_negInd k i (hcard A hA),
              baryFun_negInd k i (hcard B hB), if_pos hiA, if_neg hniB]
            exact zero_ne_one
          · refine ⟨axis_mem_base i, ?_⟩
            have hniA : i ∉ A := Finset.disjoint_right.mp hAB hiB
            rw [modelBary_axis, baryFun_negInd k i (hcard A hA),
              baryFun_negInd k i (hcard B hB), if_neg hniA, if_pos hiB]
            exact one_ne_zero
      rw [columnDist, he, Finset.card_image_of_injective _ axis_injective,
        Finset.card_union_of_disjoint hAB, hcard A hA, hcard B hB]
    rw [hdist, Nat.cast_add] at hcol
    linarith
  exact ⟨⟨hlower, fun h => (hupper h).scalar⟩, ⟨fun h => hlower h.scalar, hupper⟩⟩

end ModelPolytope

#print axioms proper_hanner_of_facets
#print axioms hannerFace_union_of_proj_sep
#print axioms hannerFace_pyramid
#print axioms hannerFace_simplex_of_deltas
#print axioms hannerFace_cross_of_biorth
#print axioms affine_decomp
#print axioms model_vertices
#print axioms model_base_maxFace
#print axioms model_base_simplex
#print axioms model_barycentric
#print axioms model_facet_of_pinned
#print axioms model_pinned_constant_of_twoLevel
#print axioms model_twoLevel_of_witness
#print axioms hannerFace_baseFinset
#print axioms model_base_costs
end Winter.Neon
