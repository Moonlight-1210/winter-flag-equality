import NeonSimplexModel
import WinterBadFacet

/-!
Section 2 of `SimplexObstructions.md`: recovering the uniform covering `k`-set system `Z`
from any minimal failure `P` with a failed simplex facet `F`, proving injectivity, the
ridge-exclusion intersection rule (`|A ∩ B| ∈ {0, k-1}`), the exact affine equivalence
`MarkedEquiv P F (modelFinset Z) (baseFinset ι)` (and in `Fin d → ℝ`), transfer of
`MinimalFailure` / `FailedSimplexFacet` / both extension costs under `MarkedEquiv`,
and uniqueness of `Z` up to coordinate permutation.
-/
noncomputable section
open scoped Classical Pointwise
open AffineExtension Set
namespace Winter.Neon
open Cloud

section MarkedEquivSection
variable {E E' E'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']

/-- Affine equivalence between marked polytope pairs `(conv P, conv F)` and `(conv Q, conv G)`. -/
def MarkedEquiv (P F : Finset E) (Q G : Finset E') : Prop :=
  ∃ (φ : E →ᵃ[ℝ] E') (ψ : E' →ᵃ[ℝ] E),
    φ '' convexHull ℝ (P : Set E) = convexHull ℝ (Q : Set E') ∧
    ψ '' convexHull ℝ (Q : Set E') = convexHull ℝ (P : Set E) ∧
    φ '' convexHull ℝ (F : Set E) = convexHull ℝ (G : Set E') ∧
    ψ '' convexHull ℝ (G : Set E') = convexHull ℝ (F : Set E) ∧
    (∀ x ∈ convexHull ℝ (P : Set E), ψ (φ x) = x) ∧
    (∀ y ∈ convexHull ℝ (Q : Set E'), φ (ψ y) = y)

theorem MarkedEquiv.refl (P F : Finset E) : MarkedEquiv P F P F :=
  ⟨AffineMap.id ℝ E, AffineMap.id ℝ E,
    by simp, by simp, by simp, by simp, fun _ _ => rfl, fun _ _ => rfl⟩

theorem MarkedEquiv.symm {P F : Finset E} {Q G : Finset E'}
    (h : MarkedEquiv P F Q G) : MarkedEquiv Q G P F := by
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨ψ, φ, h2, h1, h4, h3, h6, h5⟩

theorem MarkedEquiv.trans {P F : Finset E} {Q G : Finset E'} {R H : Finset E''}
    (h1 : MarkedEquiv P F Q G) (h2 : MarkedEquiv Q G R H) : MarkedEquiv P F R H := by
  obtain ⟨φ₁, ψ₁, hp1, hq1, hf1, hg1, hli1, hri1⟩ := h1
  obtain ⟨φ₂, ψ₂, hp2, hq2, hf2, hg2, hli2, hri2⟩ := h2
  refine ⟨φ₂.comp φ₁, ψ₁.comp ψ₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (φ₂ ∘ φ₁) '' _ = _; rw [Set.image_comp, hp1, hp2]
  · change (ψ₁ ∘ ψ₂) '' _ = _; rw [Set.image_comp, hq2, hq1]
  · change (φ₂ ∘ φ₁) '' _ = _; rw [Set.image_comp, hf1, hf2]
  · change (ψ₁ ∘ ψ₂) '' _ = _; rw [Set.image_comp, hg2, hg1]
  · intro x hx
    change ψ₁ (ψ₂ (φ₂ (φ₁ x))) = x
    have hx1 : φ₁ x ∈ convexHull ℝ (Q : Set E') := hp1 ▸ Set.mem_image_of_mem φ₁ hx
    rw [hli2 _ hx1, hli1 x hx]
  · intro z hz
    change φ₂ (φ₁ (ψ₁ (ψ₂ z))) = z
    have hz1 : ψ₂ z ∈ convexHull ℝ (Q : Set E') := hq2 ▸ Set.mem_image_of_mem ψ₂ hz
    rw [hri1 _ hz1, hri2 z hz]

/-- Pullback of an ambient affine functional along an affine map stays in `affineSpace`. -/
theorem comp_mem_affineSpace (φ : E →ᵃ[ℝ] E') {u : E' → ℝ} (hu : u ∈ affineSpace E') :
    (fun x => u (φ x)) ∈ affineSpace E := by
  obtain ⟨l, c, hlc⟩ := hu
  refine ⟨l.comp φ.linear, l (φ 0) + c, fun x => ?_⟩
  have hφ : φ x = φ.linear x + φ 0 := by
    simpa [vadd_eq_add] using φ.map_vadd (0 : E) x
  dsimp only
  rw [hlc (φ x), hφ, map_add, LinearMap.comp_apply, add_assoc]

/-- An affine map fixing every point of a finite set fixes its entire convex hull. -/
theorem affineMap_fixes_hull {S : Finset E} (f : E →ᵃ[ℝ] E) (hf : ∀ x ∈ S, f x = x) :
    ∀ x ∈ convexHull ℝ (S : Set E), f x = x := by
  have hconv : Convex ℝ {x : E | f x = x} := by
    intro x hx y hy a b ha hb hab
    change f (a • x + b • y) = a • x + b • y
    have hfx : f x = x := hx
    have hfy : f y = y := hy
    have hmap : f (a • x + b • y) = a • f x + b • f y := by
      have hlin (z : E) : f z = f.linear z + f 0 := by
        simpa [vadd_eq_add] using f.map_vadd (0 : E) z
      rw [hlin, hlin x, hlin y, map_add, map_smul, map_smul, smul_add, smul_add]
      have h0 : a • f 0 + b • f 0 = f 0 := by rw [← add_smul, hab, one_smul]
      calc
        a • f.linear x + b • f.linear y + f 0
            = a • f.linear x + b • f.linear y + (a • f 0 + b • f 0) := by rw [h0]
        _ = a • f.linear x + a • f 0 + (b • f.linear y + b • f 0) := by abel
    rw [hmap, hfx, hfy]
  exact fun x hx => convexHull_min (fun y hy => hf y hy) hconv hx

/-- Mutually inverse affine maps between two hulls map extreme points bijectively. -/
theorem affine_extreme_image {P : Finset E} {Q : Finset E'}
    (φ : E →ᵃ[ℝ] E') (ψ : E' →ᵃ[ℝ] E)
    (hPQ : φ '' convexHull ℝ (P : Set E) = convexHull ℝ (Q : Set E'))
    (hQP : ψ '' convexHull ℝ (Q : Set E') = convexHull ℝ (P : Set E))
    (hψφ : ∀ x ∈ convexHull ℝ (P : Set E), ψ (φ x) = x)
    (hφψ : ∀ y ∈ convexHull ℝ (Q : Set E'), φ (ψ y) = y) :
    vertices Q = (vertices P).image φ := by
  have hmap_ext : ∀ {A : Set E} {B : Set E'} (f : E →ᵃ[ℝ] E') (g : E' →ᵃ[ℝ] E),
      f '' A = B → g '' B = A →
      (∀ x ∈ A, g (f x) = x) → (∀ y ∈ B, f (g y) = y) →
      ∀ x ∈ A.extremePoints ℝ, f x ∈ B.extremePoints ℝ := by
    intro A B f g hAB hBA hgf hfg x hx
    refine ⟨hAB ▸ Set.mem_image_of_mem f hx.1, ?_⟩
    rintro y hy z hz ⟨a, b, ha, hb, hab, heq⟩
    have hgy : g y ∈ A := hBA ▸ Set.mem_image_of_mem g hy
    have hgz : g z ∈ A := hBA ▸ Set.mem_image_of_mem g hz
    have hcomb : a • g y + b • g z = x := by
      have hlin (w : E') : g w = g.linear w + g 0 := by
        simpa [vadd_eq_add] using g.map_vadd (0 : E') w
      have h0 : a • g 0 + b • g 0 = g 0 := by rw [← add_smul, hab, one_smul]
      have hgm : g (a • y + b • z) = a • g y + b • g z := by
        rw [hlin, hlin y, hlin z, map_add, map_smul, map_smul, smul_add, smul_add]
        calc
          a • g.linear y + b • g.linear z + g 0
              = a • g.linear y + b • g.linear z + (a • g 0 + b • g 0) := by rw [h0]
          _ = a • g.linear y + a • g 0 + (b • g.linear z + b • g 0) := by abel
      rw [← hgm, heq, hgf x hx.1]
    have hgyx : g y = x := hx.2 hgy hgz ⟨a, b, ha, hb, hab, hcomb⟩
    rw [← hfg y hy, hgyx]
  ext y
  rw [mem_vertices, Finset.mem_image]
  constructor
  · intro hy
    have hψy : ψ y ∈ (convexHull ℝ (P : Set E)).extremePoints ℝ := by
      refine ⟨hQP ▸ Set.mem_image_of_mem ψ hy.1, ?_⟩
      rintro u hu v hv ⟨a, b, ha, hb, hab, heq⟩
      have hφu : φ u ∈ convexHull ℝ (Q : Set E') := hPQ ▸ Set.mem_image_of_mem φ hu
      have hφv : φ v ∈ convexHull ℝ (Q : Set E') := hPQ ▸ Set.mem_image_of_mem φ hv
      have hcomb : a • φ u + b • φ v = y := by
        have hlin (w : E) : φ w = φ.linear w + φ 0 := by
          simpa [vadd_eq_add] using φ.map_vadd (0 : E) w
        have h0 : a • φ 0 + b • φ 0 = φ 0 := by rw [← add_smul, hab, one_smul]
        have hφm : φ (a • u + b • v) = a • φ u + b • φ v := by
          rw [hlin, hlin u, hlin v, map_add, map_smul, map_smul, smul_add, smul_add]
          calc
            a • φ.linear u + b • φ.linear v + φ 0
                = a • φ.linear u + b • φ.linear v + (a • φ 0 + b • φ 0) := by rw [h0]
            _ = a • φ.linear u + a • φ 0 + (b • φ.linear v + b • φ 0) := by abel
        rw [← hφm, heq, hφψ y hy.1]
      have hφuy : φ u = y := hy.2 hφu hφv ⟨a, b, ha, hb, hab, hcomb⟩
      rw [← hψφ u hu, hφuy]
    exact ⟨ψ y, mem_vertices.mpr hψy, hφψ y hy.1⟩
  · rintro ⟨x, hx, rfl⟩
    exact hmap_ext φ ψ hPQ hQP hψφ hφψ x (mem_vertices.mp hx)

/-- Transfer of polytope cloud properties across an affine equivalence of hulls. -/
theorem affine_transfer_ex {P : Finset E} {Q : Finset E'}
    (φ : E →ᵃ[ℝ] E') (ψ : E' →ᵃ[ℝ] E)
    (hPQ : φ '' convexHull ℝ (P : Set E) = convexHull ℝ (Q : Set E'))
    (hQP : ψ '' convexHull ℝ (Q : Set E') = convexHull ℝ (P : Set E))
    (hψφ : ∀ x ∈ convexHull ℝ (P : Set E), ψ (φ x) = x)
    (hφψ : ∀ y ∈ convexHull ℝ (Q : Set E'), φ (ψ y) = y)
    {T : Finset E} (hT : T ⊆ vertices P) :
    (polytope P).Ex T (vertices P) ↔ (polytope Q).Ex (T.image φ) (vertices Q) := by
  have hvQ : vertices Q = (vertices P).image φ := affine_extreme_image φ ψ hPQ hQP hψφ hφψ
  have hinj : ∀ x ∈ vertices P, ψ (φ x) = x :=
    fun x hx => hψφ x (subset_convexHull ℝ _ (extremePoints_convexHull_subset (mem_vertices.mp hx)))
  have hmem_img : ∀ x ∈ vertices P, φ x ∈ T.image φ ↔ x ∈ T := by
    intro x hx
    rw [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, hzx⟩
      have hzx' : z = x := by
        have := congrArg ψ hzx
        rwa [hinj z (hT hz), hinj x hx] at this
      rwa [← hzx']
    · intro hxT
      exact ⟨x, hxT, rfl⟩
  constructor
  · rintro ⟨_, hne, u, hu, h0, hp⟩
    refine ⟨hvQ ▸ Finset.image_subset_image hT, hne.image φ,
      fun y => u (ψ y), comp_mem_affineSpace ψ hu, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      dsimp only
      rw [hinj x (hT hx)]
      exact h0 x hx
    · intro y hy hny
      rw [hvQ] at hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      dsimp only
      rw [hinj x hx]
      exact hp x hx (fun hxT => hny (Finset.mem_image_of_mem φ hxT))
  · rintro ⟨_, hne, v, hv, h0, hp⟩
    refine ⟨hT, Finset.image_nonempty.mp hne,
      fun x => v (φ x), comp_mem_affineSpace φ hv, ?_, ?_⟩
    · intro x hx
      exact h0 (φ x) (Finset.mem_image_of_mem φ hx)
    · intro x hx hnx
      exact hp (φ x) (hvQ ▸ Finset.mem_image_of_mem φ hx) (mt (hmem_img x hx).mp hnx)

theorem affine_transfer_maxFace {P : Finset E} {Q : Finset E'}
    (φ : E →ᵃ[ℝ] E') (ψ : E' →ᵃ[ℝ] E)
    (hPQ : φ '' convexHull ℝ (P : Set E) = convexHull ℝ (Q : Set E'))
    (hQP : ψ '' convexHull ℝ (Q : Set E') = convexHull ℝ (P : Set E))
    (hψφ : ∀ x ∈ convexHull ℝ (P : Set E), ψ (φ x) = x)
    (hφψ : ∀ y ∈ convexHull ℝ (Q : Set E'), φ (ψ y) = y)
    {F : Finset E} (hF : F ⊆ vertices P) :
    (polytope P).MaxFace F (vertices P) ↔ (polytope Q).MaxFace (F.image φ) (vertices Q) := by
  have hvQ : vertices Q = (vertices P).image φ := affine_extreme_image φ ψ hPQ hQP hψφ hφψ
  have hvP : vertices P = (vertices Q).image ψ := affine_extreme_image ψ φ hQP hPQ hφψ hψφ
  have hφψv : ∀ y ∈ vertices Q, φ (ψ y) = y :=
    fun y hy => hφψ y (subset_convexHull ℝ _ (extremePoints_convexHull_subset (mem_vertices.mp hy)))
  have hψφv : ∀ x ∈ vertices P, ψ (φ x) = x :=
    fun x hx => hψφ x (subset_convexHull ℝ _ (extremePoints_convexHull_subset (mem_vertices.mp hx)))
  have himg_back : ∀ G ⊆ vertices Q, (G.image ψ).image φ = G := by
    intro G hG
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hφψv z (hG hz)]
    · intro hy
      exact ⟨ψ y, ⟨y, hy, rfl⟩, hφψv y (hG hy)⟩
  have himg_sub : ∀ {A B : Finset E}, A ⊆ vertices P → B ⊆ vertices P →
      (A.image φ ⊆ B.image φ ↔ A ⊆ B) := by
    intro A B hA hB
    constructor
    · intro hsub x hx
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp (hsub (Finset.mem_image_of_mem φ hx))
      have : z = x := by
        have := congrArg ψ hzx
        rwa [hψφv z (hB hz), hψφv x (hA hx)] at this
      rwa [← this]
    · exact Finset.image_subset_image
  constructor
  · rintro ⟨hex, hss, hmax⟩
    refine ⟨(affine_transfer_ex φ ψ hPQ hQP hψφ hφψ hF).mp hex,
      ⟨hvQ ▸ Finset.image_subset_image hF, fun hsub =>
        hss.2 ((himg_sub (Finset.Subset.refl _) hF).mp (hvQ ▸ hsub))⟩, ?_⟩
    intro G hG hFG hGss
    have hGsub : G ⊆ vertices Q := hG.1
    let G' := G.image ψ
    have hG'sub : G' ⊆ vertices P := hvP ▸ Finset.image_subset_image hGsub
    have hG'img : G'.image φ = G := himg_back G hGsub
    have hG'ex : (polytope P).Ex G' (vertices P) :=
      (affine_transfer_ex φ ψ hPQ hQP hψφ hφψ hG'sub).mpr (hG'img.symm ▸ hG)
    have hFG' : F ⊆ G' := (himg_sub hF hG'sub).mp (hG'img.symm ▸ hFG)
    have hG'ss : G' ⊂ vertices P :=
      ⟨hG'sub, fun hsub => hGss.2 (by rw [hvQ, ← hG'img]; exact Finset.image_subset_image hsub)⟩
    have hle := hmax G' hG'ex hFG' hG'ss
    rw [← hG'img]
    exact Finset.image_subset_image hle
  · rintro ⟨hex, hss, hmax⟩
    refine ⟨(affine_transfer_ex φ ψ hPQ hQP hψφ hφψ hF).mpr hex,
      ⟨hF, fun hsub => hss.2 (hvQ ▸ Finset.image_subset_image hsub)⟩, ?_⟩
    intro G hG hFG hGss
    have hGimg := (affine_transfer_ex φ ψ hPQ hQP hψφ hφψ hG.1).mp hG
    have hGss' : G.image φ ⊂ vertices Q :=
      ⟨hvQ ▸ Finset.image_subset_image hG.1,
        fun hsub => hGss.2 ((himg_sub (Finset.Subset.refl _) hG.1).mp (hvQ ▸ hsub))⟩
    have hle := hmax (G.image φ) hGimg (Finset.image_subset_image hFG) hGss'
    exact (himg_sub hG.1 hF).mp hle

/-- Full transfer of `MinimalFailure`, `FailedSimplexFacet`, and both extension costs
across a `MarkedEquiv`. -/
theorem MarkedEquiv.transfer
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {P F : Finset E} {Q G : Finset E'}
    (h : MarkedEquiv P F Q G) (hFsub : F ⊆ vertices P) (hGsub : G ⊆ vertices Q) :
    (MinimalFailure P ↔ MinimalFailure Q) ∧
    (FailedSimplexFacet P F ↔ FailedSimplexFacet Q G) ∧
    (∀ a : ℝ, ((polytope P).LiftBound (vertices P) F a ↔
      (polytope Q).LiftBound (vertices Q) G a)) ∧
    (∀ a : ℝ, ((polytope P).LinearLiftBound (vertices P) F a ↔
      (polytope Q).LinearLiftBound (vertices Q) G a)) := by
  obtain ⟨φ, ψ, hPQ, hQP, hFG, hGF, hψφ, hφψ⟩ := h
  have hvQ : vertices Q = (vertices P).image φ := affine_extreme_image φ ψ hPQ hQP hψφ hφψ
  have hvP : vertices P = (vertices Q).image ψ := affine_extreme_image ψ φ hQP hPQ hφψ hψφ
  have hFvert : vertices F = F := true_subset (P := P) hFsub
  have hGvert : vertices G = G := true_subset (P := Q) hGsub
  have hFimg : G = F.image φ := by
    have hFψφ : ∀ x ∈ convexHull ℝ (F : Set E), ψ (φ x) = x := fun x hx =>
      hψφ x (convexHull_mono (hFsub.trans (fun z hz => extremePoints_convexHull_subset (mem_vertices.mp hz))) hx)
    have hGφψ : ∀ y ∈ convexHull ℝ (G : Set E'), φ (ψ y) = y := fun y hy =>
      hφψ y (convexHull_mono (hGsub.trans (fun z hz => extremePoints_convexHull_subset (mem_vertices.mp hz))) hy)
    have := affine_extreme_image φ ψ hFG hGF hFψφ hGφψ
    rwa [hFvert, hGvert] at this
  have hψφv : ∀ x ∈ vertices P, ψ (φ x) = x :=
    fun x hx => hψφ x (subset_convexHull ℝ _ (extremePoints_convexHull_subset (mem_vertices.mp hx)))
  have hφψv : ∀ y ∈ vertices Q, φ (ψ y) = y :=
    fun y hy => hφψ y (subset_convexHull ℝ _ (extremePoints_convexHull_subset (mem_vertices.mp hy)))
  have htwo : (polytope P).TwoLevel (vertices P) ↔ (polytope Q).TwoLevel (vertices Q) := by
    constructor
    · intro ht H hH
      let H' := H.image ψ
      have hH'sub : H' ⊆ vertices P := hvP ▸ Finset.image_subset_image hH.1.1
      have hH'img : H'.image φ = H := by
        ext y
        simp only [H', Finset.mem_image]
        constructor
        · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
          rwa [hφψv z (hH.1.1 hz)]
        · intro hy
          exact ⟨ψ y, ⟨y, hy, rfl⟩, hφψv y (hH.1.1 hy)⟩
      have hH'max : (polytope P).MaxFace H' (vertices P) :=
        (affine_transfer_maxFace φ ψ hPQ hQP hψφ hφψ hH'sub).mpr (hH'img.symm ▸ hH)
      obtain ⟨u, hu, h0, h1⟩ := ht hH'max
      refine ⟨fun y => u (ψ y), comp_mem_affineSpace ψ hu,
        fun y hy => h0 (ψ y) (Finset.mem_image_of_mem ψ hy), fun y hy hny => ?_⟩
      apply h1 (ψ y) (hvP ▸ Finset.mem_image_of_mem ψ hy)
      intro hmem
      apply hny
      rw [← hH'img]
      have : φ (ψ y) ∈ H'.image φ := Finset.mem_image_of_mem φ hmem
      rwa [hφψv y hy] at this
    · intro ht H hH
      have hHmax : (polytope Q).MaxFace (H.image φ) (vertices Q) :=
        (affine_transfer_maxFace φ ψ hPQ hQP hψφ hφψ hH.1.1).mp hH
      obtain ⟨v, hv, h0, h1⟩ := ht hHmax
      refine ⟨fun x => v (φ x), comp_mem_affineSpace φ hv,
        fun x hx => h0 (φ x) (Finset.mem_image_of_mem φ hx), fun x hx hnx => ?_⟩
      apply h1 (φ x) (hvQ ▸ Finset.mem_image_of_mem φ hx)
      intro hmem
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hmem
      have : z = x := by
        have := congrArg ψ hzx
        rwa [hψφv z (hH.1.1 hz), hψφv x hx] at this
      exact hnx (this ▸ hz)
  have hhanner : HannerFace (convexHull ℝ (P : Set E)) ↔ HannerFace (convexHull ℝ (Q : Set E')) :=
    ⟨fun hH => hPQ ▸ hH.affine_image φ ψ hψφ, fun hH => hQP ▸ hH.affine_image ψ φ hφψ⟩
  have hproper :
      (∀ T, (polytope P).Ex T (vertices P) → T ⊂ vertices P →
        HannerFace (convexHull ℝ (T : Set E))) ↔
      (∀ T, (polytope Q).Ex T (vertices Q) → T ⊂ vertices Q →
        HannerFace (convexHull ℝ (T : Set E'))) := by
    constructor
    · intro hp T hT hTss
      let T' := T.image ψ
      have hT'sub : T' ⊆ vertices P := hvP ▸ Finset.image_subset_image hT.1
      have hT'img : T'.image φ = T := by
        ext y
        simp only [T', Finset.mem_image]
        constructor
        · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩; rwa [hφψv z (hT.1 hz)]
        · intro hy; exact ⟨ψ y, ⟨y, hy, rfl⟩, hφψv y (hT.1 hy)⟩
      have hT'ex : (polytope P).Ex T' (vertices P) :=
        (affine_transfer_ex φ ψ hPQ hQP hψφ hφψ hT'sub).mpr (hT'img.symm ▸ hT)
      have hT'ss : T' ⊂ vertices P :=
        ⟨hT'sub, fun hsub => hTss.2 (by rw [hvQ, ← hT'img]; exact Finset.image_subset_image hsub)⟩
      have hH := hp T' hT'ex hT'ss
      have hψφT' : ∀ x ∈ convexHull ℝ (T' : Set E), ψ (φ x) = x := fun x hx =>
        hψφ x (convexHull_mono (hT'sub.trans (fun z hz =>
          extremePoints_convexHull_subset (mem_vertices.mp hz))) hx)
      have himg := hH.affine_image φ ψ hψφT'
      rwa [AffineMap.image_convexHull, ← Finset.coe_image, hT'img] at himg
    · intro hp T hT hTss
      have hTex : (polytope Q).Ex (T.image φ) (vertices Q) :=
        (affine_transfer_ex φ ψ hPQ hQP hψφ hφψ hT.1).mp hT
      have hTss' : T.image φ ⊂ vertices Q :=
        ⟨hvQ ▸ Finset.image_subset_image hT.1, fun hsub => by
          apply hTss.2
          intro x hx
          have hx' : φ x ∈ T.image φ := hsub (hvQ ▸ Finset.mem_image_of_mem φ hx)
          obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx'
          have : z = x := by
            have := congrArg ψ hzx
            rwa [hψφv z (hT.1 hz), hψφv x hx] at this
          rwa [← this]⟩
      have hH := hp (T.image φ) hTex hTss'
      have hφψT : ∀ y ∈ convexHull ℝ (↑(T.image φ) : Set E'), φ (ψ y) = y := fun y hy =>
        hφψ y (convexHull_mono ((hvQ ▸ Finset.image_subset_image hT.1).trans (fun z hz =>
          extremePoints_convexHull_subset (mem_vertices.mp hz))) hy)
      have himg := hH.affine_image ψ φ hφψT
      rw [AffineMap.image_convexHull, ← Finset.coe_image] at himg
      have hback : (T.image φ).image ψ = T := by
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; rwa [hψφv z (hT.1 hz)]
        · intro hx; exact ⟨φ x, ⟨x, hx, rfl⟩, hψφv x (hT.1 hx)⟩
      rwa [hback] at himg
  have hmin_iff : MinimalFailure P ↔ MinimalFailure Q := by
    simp only [MinimalFailure, hvQ, Finset.image_nonempty, htwo, hhanner, hproper]
  have hlift : ∀ a : ℝ, ((polytope P).LiftBound (vertices P) F a ↔
      (polytope Q).LiftBound (vertices Q) G a) := by
    intro a
    constructor
    · intro hL u hu hbd
      obtain ⟨v, hv, hveq, hvbd⟩ := hL (fun x => u (φ x)) (comp_mem_affineSpace φ hu)
        (fun x hx => hbd (φ x) (hFimg ▸ Finset.mem_image_of_mem φ hx))
      refine ⟨fun y => v (ψ y), comp_mem_affineSpace ψ hv, ?_, ?_⟩
      · intro y hy
        rw [hFimg] at hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        dsimp only
        rw [hψφv x (hFsub hx), hveq x hx]
      · intro y hy
        exact hvbd (ψ y) (hvP ▸ Finset.mem_image_of_mem ψ hy)
    · intro hL u hu hbd
      obtain ⟨v, hv, hveq, hvbd⟩ := hL (fun y => u (ψ y)) (comp_mem_affineSpace ψ hu)
        (fun y hy => by
          rw [hFimg] at hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          rw [hψφv x (hFsub hx)]
          exact hbd x hx)
      refine ⟨fun x => v (φ x), comp_mem_affineSpace φ hv, ?_, ?_⟩
      · intro x hx
        have := hveq (φ x) (hFimg ▸ Finset.mem_image_of_mem φ hx)
        rwa [hψφv x (hFsub hx)] at this
      · intro x hx
        exact hvbd (φ x) (hvQ ▸ Finset.mem_image_of_mem φ hx)
  have hlin : ∀ a : ℝ, ((polytope P).LinearLiftBound (vertices P) F a ↔
      (polytope Q).LinearLiftBound (vertices Q) G a) := by
    intro a
    constructor
    · rintro ⟨R, hRV, hReq, hRbd⟩
      let e : (G → ℝ) →ₗ[ℝ] (F → ℝ) :=
        { toFun := fun f i => f ⟨φ i.val, hFimg ▸ Finset.mem_image_of_mem φ i.property⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let R' : (G → ℝ) →ₗ[ℝ] (E' → ℝ) :=
        { toFun := fun f y => R (e f) (ψ y)
          map_add' := fun f₁ f₂ => by ext y; simp [map_add]
          map_smul' := fun c f => by ext y; simp [map_smul] }
      refine ⟨R', fun f => comp_mem_affineSpace ψ (hRV (e f)), ?_, ?_⟩
      · intro f j
        have hj' : j.val ∈ F.image φ := by rw [← hFimg]; exact j.property
        obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp hj'
        change R (e f) (ψ j.val) = f j
        rw [← hxj, hψφv x (hFsub hx), hReq (e f) ⟨x, hx⟩]
        simp [e, hxj]
      · intro f hf y hy
        exact hRbd (e f) (fun i => hf _) (ψ y) (hvP ▸ Finset.mem_image_of_mem ψ hy)
    · rintro ⟨R, hRV, hReq, hRbd⟩
      let e : (F → ℝ) →ₗ[ℝ] (G → ℝ) :=
        { toFun := fun f j => f ⟨ψ j.val, by
            have hj' : j.val ∈ F.image φ := by rw [← hFimg]; exact j.property
            obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp hj'
            rwa [← hxj, hψφv x (hFsub hx)]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let R' : (F → ℝ) →ₗ[ℝ] (E → ℝ) :=
        { toFun := fun f x => R (e f) (φ x)
          map_add' := fun f₁ f₂ => by ext x; simp [map_add]
          map_smul' := fun c f => by ext x; simp [map_smul] }
      refine ⟨R', fun f => comp_mem_affineSpace φ (hRV (e f)), ?_, ?_⟩
      · intro f i
        change R (e f) (φ i.val) = f i
        rw [hReq (e f) ⟨φ i.val, hFimg ▸ Finset.mem_image_of_mem φ i.property⟩]
        change f ⟨ψ (φ i.val), _⟩ = f i
        congr 1
        exact Subtype.ext (hψφv i.val (hFsub i.property))
      · intro f hf x hx
        exact hRbd (e f) (fun j => hf _) (φ x) (hvQ ▸ Finset.mem_image_of_mem φ hx)
  have hcardFG : F.card = G.card := by
    rw [hFimg]
    exact (Finset.card_image_of_injOn (fun x hx y hy hxy => by
      have := congrArg ψ hxy
      rwa [hψφv x (hFsub hx), hψφv y (hFsub hy)] at this)).symm
  have hrank : (polytope P).rankV F = (polytope Q).rankV G := by
    let equivFG : F ≃ G :=
      { toFun := fun i => ⟨φ i.val, hFimg ▸ Finset.mem_image_of_mem φ i.property⟩
        invFun := fun j => ⟨ψ j.val, by
          have hj' : j.val ∈ F.image φ := by rw [← hFimg]; exact j.property
          obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp hj'
          rwa [← hxj, hψφv x (hFsub hx)]⟩
        left_inv := fun i => Subtype.ext (hψφv i.val (hFsub i.property))
        right_inv := fun j => Subtype.ext (hφψv j.val (hGsub j.property)) }
    let eLin : (F → ℝ) ≃ₗ[ℝ] (G → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ equivFG.symm
    have hmap : ((polytope P).Space F).map eLin.toLinearMap = (polytope Q).Space G := by
      ext g
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨f, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
        refine ⟨⟨fun y => u (ψ y), comp_mem_affineSpace ψ hu⟩, ?_⟩
        ext j
        rfl
      · rintro ⟨⟨v, hv⟩, rfl⟩
        refine ⟨fun i : F => v (φ i.val), ⟨⟨fun x => v (φ x), comp_mem_affineSpace φ hv⟩, rfl⟩, ?_⟩
        ext j
        change v (φ (ψ j.val)) = v j.val
        rw [hφψv j.val (hGsub j.property)]
    rw [Cloud.rankV, Cloud.rankV, ← hmap]
    exact (LinearEquiv.finrank_map_eq eLin ((polytope P).Space F)).symm
  have hfailed : FailedSimplexFacet P F ↔ FailedSimplexFacet Q G := by
    have hmax_iff : (polytope P).MaxFace F (vertices P) ↔ (polytope Q).MaxFace G (vertices Q) :=
      hFimg ▸ affine_transfer_maxFace φ ψ hPQ hQP hψφ hφψ hFsub
    simp only [FailedSimplexFacet, hmax_iff, hcardFG, hrank, hlift 1]
  exact ⟨hmin_iff, hfailed, hlift, hlin⟩

end MarkedEquivSection

section CoordinatePerm
variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- Relabeling coordinates `σ : ι ≃ ι'` gives a `MarkedEquiv` of standard models. -/
theorem model_markedEquiv_reindex (σ : ι ≃ ι') (Z : Finset (Finset ι)) :
    MarkedEquiv (modelFinset Z) (baseFinset ι)
      (modelFinset (Z.image (Finset.map σ.toEmbedding))) (baseFinset ι') := by
  let φ : (ι → ℝ) →ᵃ[ℝ] (ι' → ℝ) := (LinearEquiv.funCongrLeft ℝ ℝ σ.symm).toLinearMap.toAffineMap
  let ψ : (ι' → ℝ) →ᵃ[ℝ] (ι → ℝ) := (LinearEquiv.funCongrLeft ℝ ℝ σ).toLinearMap.toAffineMap
  have hφ_axis (i : ι) : φ (axis i) = axis (σ i) := by
    ext j
    change (if σ.symm j = i then (1 : ℝ) else 0) = if j = σ i then 1 else 0
    simp [Equiv.symm_apply_eq]
  have hφ_neg (A : Finset ι) : φ (negInd A) = negInd (A.map σ.toEmbedding) := by
    ext j
    change (if σ.symm j ∈ A then (-1 : ℝ) else 0) = if j ∈ A.map σ.toEmbedding then -1 else 0
    simp
  have hψφ (x : ι → ℝ) : ψ (φ x) = x := by
    ext i; change x (σ.symm (σ i)) = x i; simp
  have hφψ (y : ι' → ℝ) : φ (ψ y) = y := by
    ext j; change y (σ (σ.symm j)) = y j; simp
  have hbase : φ '' (baseFinset ι : Set (ι → ℝ)) = (baseFinset ι' : Set (ι' → ℝ)) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, baseFinset, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨σ i, (hφ_axis i).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨axis (σ.symm j), ⟨σ.symm j, rfl⟩, by rw [hφ_axis, σ.apply_symm_apply]⟩
  have hmod : φ '' (modelFinset Z : Set (ι → ℝ)) =
      (modelFinset (Z.image (Finset.map σ.toEmbedding)) : Set (ι' → ℝ)) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, mem_modelFinset_iff, Finset.mem_image]
    constructor
    · rintro ⟨_, (⟨i, rfl⟩ | ⟨A, hA, rfl⟩), rfl⟩
      · exact Or.inl ⟨σ i, hφ_axis i⟩
      · exact Or.inr ⟨A.map σ.toEmbedding, ⟨A, hA, rfl⟩, hφ_neg A⟩
    · rintro (⟨j, rfl⟩ | ⟨B, ⟨A, hA, rfl⟩, rfl⟩)
      · exact ⟨axis (σ.symm j), Or.inl ⟨σ.symm j, rfl⟩, by rw [hφ_axis, σ.apply_symm_apply]⟩
      · exact ⟨negInd A, Or.inr ⟨A, hA, rfl⟩, hφ_neg A⟩
  have hP : φ '' convexHull ℝ (modelFinset Z : Set (ι → ℝ)) =
      convexHull ℝ (modelFinset (Z.image (Finset.map σ.toEmbedding)) : Set (ι' → ℝ)) := by
    rw [AffineMap.image_convexHull, hmod]
  have hF : φ '' convexHull ℝ (baseFinset ι : Set (ι → ℝ)) =
      convexHull ℝ (baseFinset ι' : Set (ι' → ℝ)) := by
    rw [AffineMap.image_convexHull, hbase]
  refine ⟨φ, ψ, hP, ?_, hF, ?_, fun x _ => hψφ x, fun y _ => hφψ y⟩
  · rw [← hP, Set.image_image]; simp [hψφ]
  · rw [← hF, Set.image_image]; simp [hψφ]

/-- Uniqueness of the recovered family `Z` up to coordinate permutation:
a `MarkedEquiv` between two uniform covering models induces a bijection `σ : ι ≃ ι'`
carrying `Z₁` onto `Z₂`. -/
theorem model_unique_up_to_perm
    {Z₁ : Finset (Finset ι)} {Z₂ : Finset (Finset ι')} {k₁ k₂ : ℕ}
    (hZ₁ : Z₁.Nonempty) (hcard₁ : ∀ A ∈ Z₁, A.card = k₁) (hcov₁ : ∀ i : ι, ∃ A ∈ Z₁, i ∈ A)
    (hcard₂ : ∀ B ∈ Z₂, B.card = k₂) (hcov₂ : ∀ j : ι', ∃ B ∈ Z₂, j ∈ B)
    (heq : MarkedEquiv (modelFinset Z₁) (baseFinset ι) (modelFinset Z₂) (baseFinset ι')) :
    k₁ = k₂ ∧ ∃ σ : ι ≃ ι', Z₂ = Z₁.image (Finset.map σ.toEmbedding) := by
  obtain ⟨φ, ψ, hPQ, hQP, hFG, hGF, hψφ, hφψ⟩ := heq
  have hv1 : vertices (modelFinset Z₁) = modelFinset Z₁ := model_vertices hcard₁
  have hv2 : vertices (modelFinset Z₂) = modelFinset Z₂ := model_vertices hcard₂
  have hmod2 : modelFinset Z₂ = (modelFinset Z₁).image φ := by
    have := affine_extreme_image φ ψ hPQ hQP hψφ hφψ
    rw [hv1, hv2] at this
    convert this
  have hmod1 : modelFinset Z₁ = (modelFinset Z₂).image ψ := by
    have := affine_extreme_image ψ φ hQP hPQ hφψ hψφ
    rw [hv1, hv2] at this
    convert this
  have hbase1v : vertices (baseFinset ι) = baseFinset ι :=
    true_subset (P := modelFinset Z₁) (hv1.symm ▸ base_subset_model Z₁)
  have hbase2v : vertices (baseFinset ι') = baseFinset ι' :=
    true_subset (P := modelFinset Z₂) (hv2.symm ▸ base_subset_model Z₂)
  have hbase2 : baseFinset ι' = (baseFinset ι).image φ := by
    have h1 : ∀ x ∈ convexHull ℝ (baseFinset ι : Set (ι → ℝ)), ψ (φ x) = x := fun x hx =>
      hψφ x (convexHull_mono (base_subset_model Z₁) hx)
    have h2 : ∀ y ∈ convexHull ℝ (baseFinset ι' : Set (ι' → ℝ)), φ (ψ y) = y := fun y hy =>
      hφψ y (convexHull_mono (base_subset_model Z₂) hy)
    have := affine_extreme_image φ ψ hFG hGF h1 h2
    rw [hbase1v, hbase2v] at this
    convert this
  have hbase1 : baseFinset ι = (baseFinset ι').image ψ := by
    have h1 : ∀ x ∈ convexHull ℝ (baseFinset ι : Set (ι → ℝ)), ψ (φ x) = x := fun x hx =>
      hψφ x (convexHull_mono (base_subset_model Z₁) hx)
    have h2 : ∀ y ∈ convexHull ℝ (baseFinset ι' : Set (ι' → ℝ)), φ (ψ y) = y := fun y hy =>
      hφψ y (convexHull_mono (base_subset_model Z₂) hy)
    have := affine_extreme_image ψ φ hGF hFG h2 h1
    rw [hbase1v, hbase2v] at this
    convert this
  have hσ_ex : ∀ i : ι, ∃ j : ι', φ (axis i) = axis j := fun i => by
    have hm : φ (axis i) ∈ baseFinset ι' := hbase2 ▸ Finset.mem_image_of_mem φ (axis_mem_base i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    exact ⟨j, hj.symm⟩
  have hτ_ex : ∀ j : ι', ∃ i : ι, ψ (axis j) = axis i := fun j => by
    have hm : ψ (axis j) ∈ baseFinset ι := hbase1 ▸ Finset.mem_image_of_mem ψ (axis_mem_base j)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact ⟨i, hi.symm⟩
  choose σ hσ using hσ_ex
  choose τ hτ using hτ_ex
  have hψφm : ∀ x ∈ modelFinset Z₁, ψ (φ x) = x :=
    fun x hx => hψφ x (subset_convexHull ℝ _ hx)
  have hφψm : ∀ y ∈ modelFinset Z₂, φ (ψ y) = y :=
    fun y hy => hφψ y (subset_convexHull ℝ _ hy)
  let e : ι ≃ ι' :=
    { toFun := σ
      invFun := τ
      left_inv := fun i => axis_injective (by
        rw [← hτ (σ i), ← hσ i, hψφm (axis i) (axis_mem_model Z₁ i)])
      right_inv := fun j => axis_injective (by
        rw [← hσ (τ j), ← hτ j, hφψm (axis j) (axis_mem_model Z₂ j)]) }
  have hneg_img : ∀ A ∈ Z₁, ∃ B ∈ Z₂, φ (negInd A) = negInd B := by
    intro A hA
    have hm : φ (negInd A) ∈ modelFinset Z₂ :=
      hmod2 ▸ Finset.mem_image_of_mem φ (negInd_mem_model hA)
    rcases mem_modelFinset_iff.mp hm with ⟨j, hj⟩ | ⟨B, hB, hB'⟩
    · exfalso
      have hback := congrArg ψ hj
      rw [hψφm (negInd A) (negInd_mem_model hA), hτ j] at hback
      exact negInd_notMem_base (hcard₁ A hA) (hback ▸ axis_mem_base (τ j))
    · exact ⟨B, hB, hB'⟩
  have hneg_pre : ∀ B ∈ Z₂, ∃ A ∈ Z₁, φ (negInd A) = negInd B := by
    intro B hB
    have hm : ψ (negInd B) ∈ modelFinset Z₁ :=
      hmod1 ▸ Finset.mem_image_of_mem ψ (negInd_mem_model hB)
    rcases mem_modelFinset_iff.mp hm with ⟨i, hi⟩ | ⟨A, hA, hA'⟩
    · exfalso
      have hback := congrArg φ hi
      rw [hφψm (negInd B) (negInd_mem_model hB), hσ i] at hback
      exact negInd_notMem_base (hcard₂ B hB) (hback ▸ axis_mem_base (σ i))
    · refine ⟨A, hA, ?_⟩
      rw [← hA', hφψm (negInd B) (negInd_mem_model hB)]
  have hbary_pull : ∀ i : ι, ∀ x ∈ modelFinset Z₁,
      baryFun k₂ (e i) (φ x) = baryFun k₁ i x := by
    intro i
    have hmem : (fun x => baryFun k₂ (e i) (φ x) - baryFun k₁ i x) ∈ affineSpace (ι → ℝ) :=
      (affineSpace _).sub_mem
        (comp_mem_affineSpace φ (baryFun_mem_affineSpace k₂ (e i)))
        (baryFun_mem_affineSpace k₁ i)
    obtain ⟨a, b, hab⟩ := affine_decomp hmem k₁
    have ha0 : ∀ j : ι, a j = 0 := fun j => by
      have h1 := hab (axis j)
      rw [slackFun_axis, hσ j, baryFun_axis, baryFun_axis] at h1
      have hσe : σ j = e j := rfl
      rw [hσe, e.injective.eq_iff] at h1
      linarith
    have hdiff : ∀ A ∈ Z₁, baryFun k₂ (e i) (φ (negInd A)) = baryFun k₁ i (negInd A) + b := by
      intro A hA
      have h1 := hab (negInd A)
      rw [slackFun_negInd k₁ a b (hcard₁ A hA)] at h1
      simp only [ha0, Finset.sum_const_zero, sub_zero] at h1
      linarith
    have hb_ge : 0 ≤ b := by
      obtain ⟨A, hA, hiA⟩ := hcov₁ i
      obtain ⟨B, hB, hAB⟩ := hneg_img A hA
      have h1 := hdiff A hA
      rw [hAB, baryFun_negInd k₁ i (hcard₁ A hA), if_pos hiA,
        baryFun_negInd k₂ (e i) (hcard₂ B hB)] at h1
      split at h1 <;> linarith
    have hb_le : b ≤ 0 := by
      obtain ⟨B, hB, hiB⟩ := hcov₂ (e i)
      obtain ⟨A, hA, hAB⟩ := hneg_pre B hB
      have h1 := hdiff A hA
      rw [hAB, baryFun_negInd k₂ (e i) (hcard₂ B hB), if_pos hiB,
        baryFun_negInd k₁ i (hcard₁ A hA)] at h1
      split at h1 <;> linarith
    have hb0 : b = 0 := le_antisymm hb_le hb_ge
    intro x _
    have h1 := hab x
    have hsl0 : slackFun k₁ a b x = 0 := by
      simp [slackFun, ha0, hb0]
    linarith
  have hmap_eq : ∀ A ∈ Z₁, ∀ B ∈ Z₂, φ (negInd A) = negInd B → B = A.map e.toEmbedding := by
    intro A hA B hB hAB
    ext j
    rw [Finset.mem_map]
    constructor
    · intro hjB
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      have h1 := hbary_pull (e.symm j) (negInd A) (negInd_mem_model hA)
      rw [e.apply_symm_apply, hAB, baryFun_negInd k₂ j (hcard₂ B hB), if_pos hjB,
        baryFun_negInd k₁ (e.symm j) (hcard₁ A hA)] at h1
      by_contra hni
      simp [hni] at h1
    · rintro ⟨i, hiA, rfl⟩
      have h1 := hbary_pull i (negInd A) (negInd_mem_model hA)
      rw [hAB, baryFun_negInd k₁ i (hcard₁ A hA), if_pos hiA,
        baryFun_negInd k₂ (e i) (hcard₂ B hB)] at h1
      by_contra hni
      have hni' : e i ∉ B := hni
      simp [hni'] at h1
  have hZeq : Z₂ = Z₁.image (Finset.map e.toEmbedding) := by
    ext B
    rw [Finset.mem_image]
    constructor
    · intro hB
      obtain ⟨A, hA, hAB⟩ := hneg_pre B hB
      exact ⟨A, hA, (hmap_eq A hA B hB hAB).symm⟩
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨B, hB, hAB⟩ := hneg_img A hA
      rwa [← hmap_eq A hA B hB hAB]
  obtain ⟨A₀, hA₀⟩ := hZ₁
  have hk : k₁ = k₂ := by
    have hB₀ : A₀.map e.toEmbedding ∈ Z₂ := hZeq ▸ Finset.mem_image_of_mem _ hA₀
    have hc2 := hcard₂ _ hB₀
    rw [Finset.card_map, hcard₁ A₀ hA₀] at hc2
    exact hc2
  exact ⟨hk, e, hZeq⟩

end CoordinatePerm

section Recovery
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a minimal failure `P` with failed simplex facet `F`, every binary barycentric lift
takes both `0` and `1` on the off-facet vertices `vertices P \ F` (otherwise `P` would be
a pyramid over a proper Hanner face, hence Hanner itself). -/
theorem minimal_bary_attains_zero_one {P F : Finset E}
    (hmin : MinimalFailure P) (hF : FailedSimplexFacet P F)
    {r : E → Func E} (hb : (polytope P).BinaryBarycentric (vertices P) F r)
    {i : E} (hi : i ∈ F) :
    (∃ x ∈ vertices P \ F, r i x = 0) ∧ (∃ x ∈ vertices P \ F, r i x = 1) := by
  let S := vertices P
  have ht := hmin.2.1
  have hloss : (polytope P).FirstLoss S F :=
    firstLoss_of_bad_facet ht hmin.2.2.2 hF.1 hF.2.2
  obtain ⟨z₀, hz₀⟩ := Finset.sdiff_nonempty.mpr hF.1.2.1.2
  have hk2 : 2 ≤ (zeroSet F r z₀).card := (hloss.simplex_cost ht hb hz₀).1
  have hFcard2 : 2 ≤ F.card :=
    le_trans hk2 (Finset.card_le_card (Finset.filter_subset _ _))
  have hSe_ne : (S.erase i).Nonempty := by
    have hFer : (F.erase i).Nonempty := by
      have : 0 < (F.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
      exact Finset.card_pos.mp this
    obtain ⟨j, hj⟩ := hFer
    exact ⟨j, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,
      hF.1.1.1 (Finset.erase_subset _ _ hj)⟩⟩
  have pyramid_contra : ∀ u ∈ affineSpace E, u i = 1 → (∀ y ∈ S.erase i, u y = 0) → False := by
    intro u hu hui hu0
    have hiS : i ∈ S := hF.1.1.1 hi
    have hEx : (polytope P).Ex (S.erase i) S :=
      ⟨Finset.erase_subset _ _, hSe_ne, u, hu, hu0, fun y hy hny => by
        have hyi : y = i := by
          by_contra hne
          exact hny (Finset.mem_erase.mpr ⟨hne, hy⟩)
        rw [hyi, hui]; exact zero_lt_one⟩
    have hHsub : HannerFace (convexHull ℝ (↑(S.erase i) : Set E)) :=
      hmin.2.2.2 (S.erase i) hEx (Finset.erase_ssubset hiS)
    have hHP := hannerFace_pyramid hHsub u hu hui hu0
    rw [Finset.insert_erase hiS, vertices_hull] at hHP
    exact hmin.2.2.1 hHP
  constructor
  · by_contra hno
    push Not at hno
    obtain ⟨t, htV, ht0, ht1⟩ := ht hF.1
    let u : E → ℝ := fun z => r i z - t z
    have hu : u ∈ affineSpace E := (affineSpace E).sub_mem (hb i hi).1 htV
    have hui : u i = 1 := by simp [u, (hb i hi).2.2 i hi, ht0 i hi]
    have hu0 : ∀ y ∈ S.erase i, u y = 0 := by
      intro y hy
      obtain ⟨hyi, hyS⟩ := Finset.mem_erase.mp hy
      by_cases hyF : y ∈ F
      · simp [u, (hb i hi).2.2 y hyF, Ne.symm hyi, ht0 y hyF]
      · have hri1 : r i y = 1 := ((hb i hi).2.1 y hyS).resolve_left
          (hno y (Finset.mem_sdiff.mpr ⟨hyS, hyF⟩))
        simp [u, hri1, ht1 y hyS hyF]
    exact pyramid_contra u hu hui hu0
  · by_contra hno
    push Not at hno
    have hui : r i i = 1 := by simp [(hb i hi).2.2 i hi]
    have hu0 : ∀ y ∈ S.erase i, r i y = 0 := by
      intro y hy
      obtain ⟨hyi, hyS⟩ := Finset.mem_erase.mp hy
      by_cases hyF : y ∈ F
      · simp [(hb i hi).2.2 y hyF, Ne.symm hyi]
      · exact ((hb i hi).2.1 y hyS).resolve_right
          (hno y (Finset.mem_sdiff.mpr ⟨hyS, hyF⟩))
    exact pyramid_contra (r i) (hb i hi).1 hui hu0

omit [FiniteDimensional ℝ E] in
/-- Zero sets `zeroSet F r` are injective on off-facet vertices `vertices P \ F`. -/
theorem zeroSet_injOn {P F : Finset E}
    (ht : (polytope P).TwoLevel (vertices P))
    (hf : (polytope P).MaxFace F (vertices P))
    {r : E → Func E} (hb : (polytope P).BinaryBarycentric (vertices P) F r)
    {x y : E} (hx : x ∈ vertices P \ F) (hy : y ∈ vertices P \ F)
    (heq : zeroSet F r x = zeroSet F r y) : x = y := by
  by_contra hne
  obtain ⟨hxS, hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyS, hyf⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨u, hu, hux, huy_pos⟩ := (polytope P).exposed x hxS
  let v : E → ℝ := ∑ i ∈ F, u i • r i
  have hv : v ∈ (polytope P).V :=
    (polytope P).V.sum_mem fun i hi => (polytope P).V.smul_mem _ (hb i hi).1
  have huv : ∀ j ∈ F, u j = v j := by
    intro j hj
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem j hj
      (fun i hi hne' => by simp [(hb i hi).2.2 j hj, hne'])]
    simp [(hb j hj).2.2 j hj]
  have hdiff := ht.equal_diff hf hxS hxf hyS hyf hu hv huv
  have hreq : ∀ i ∈ F, r i x = r i y := by
    intro i hi
    have hiff : r i x = 0 ↔ r i y = 0 := by
      have hm : i ∈ zeroSet F r x ↔ i ∈ zeroSet F r y := by rw [heq]
      simpa [zeroSet, hi] using hm
    rcases (hb i hi).2.1 x hxS with hx0 | hx1 <;>
      rcases (hb i hi).2.1 y hyS with hy0 | hy1 <;>
      simp_all
  have hv_eq : v x = v y := by
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [hreq i hi]
  have hpos := huy_pos y hyS (Ne.symm hne)
  linarith

omit [FiniteDimensional ℝ E] in
/-- Ridge-exclusion intersection rule: on a first loss at a simplex facet `F`,
any two distinct off-facet vertices have zero sets that are either disjoint or meet
in exactly `k - 1` elements. -/
theorem zeroSet_inter_dichotomy {P F : Finset E}
    (hloss : (polytope P).FirstLoss (vertices P) F)
    (ht : (polytope P).TwoLevel (vertices P))
    {r : E → Func E} (hb : (polytope P).BinaryBarycentric (vertices P) F r)
    {k : ℕ} (hcard : ∀ z ∈ vertices P \ F, (zeroSet F r z).card = k)
    {x y : E} (hx : x ∈ vertices P \ F) (hy : y ∈ vertices P \ F) (hne : x ≠ y) :
    Disjoint (zeroSet F r x) (zeroSet F r y) ∨
      (zeroSet F r x ∩ zeroSet F r y).card = k - 1 := by
  have hf := hloss.pair.1
  let D := zeroSet F r y \ zeroSet F r x
  have hDsub : D ⊆ F := (Finset.sdiff_subset).trans (Finset.filter_subset _ _)
  by_cases hD2 : 2 ≤ D.card
  · left
    let u : E → ℝ := ∑ i ∈ D, r i
    have hu : u ∈ (polytope P).V :=
      (polytope P).V.sum_mem fun i hi => (hb i (hDsub hi)).1
    have hbin : ∀ z ∈ F, u z = 0 ∨ u z = 1 := by
      intro z hz
      have huz : u z = if z ∈ D then 1 else 0 := by
        simp only [u, Finset.sum_apply]
        by_cases hzD : z ∈ D
        · rw [if_pos hzD, Finset.sum_eq_single_of_mem z hzD
            (fun i hi hne' => by simp [(hb i (hDsub hi)).2.2 z hz, hne'])]
          simp [(hb z hz).2.2 z hz]
        · rw [if_neg hzD]
          exact Finset.sum_eq_zero fun i hi => by
            have hiz : i ≠ z := fun h => hzD (h ▸ hi)
            simp [(hb i (hDsub hi)).2.2 z hz, hiz]
      rw [huz]
      split <;> simp
    have hux : u x = (D.card : ℝ) := by
      simp only [u, Finset.sum_apply]
      have h1 : ∀ i ∈ D, r i x = 1 := fun i hi => by
        obtain ⟨hiy, hnix⟩ := Finset.mem_sdiff.mp hi
        have hiF : i ∈ F := (Finset.mem_filter.mp hiy).1
        have hne0 : r i x ≠ 0 := fun h0 => hnix (Finset.mem_filter.mpr ⟨hiF, h0⟩)
        exact ((hb i hiF).2.1 x (Finset.mem_sdiff.mp hx).1).resolve_left hne0
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have huy : u y = 0 := by
      simp only [u, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi =>
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    have hgt : 1 < u x - u y := by
      rw [hux, huy, sub_zero]
      have : (2 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD2
      linarith
    exact hloss.disjoint_zeros ht hb hx hy hu hbin hgt
  · right
    have hsum := Finset.card_sdiff_add_card_inter (zeroSet F r y) (zeroSet F r x)
    rw [hcard y hy, Finset.inter_comm] at hsum
    change D.card + (zeroSet F r x ∩ zeroSet F r y).card = k at hsum
    have hDne0 : D.card ≠ 0 := by
      intro h0
      have hsub : zeroSet F r y ⊆ zeroSet F r x :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard x hx, hcard y hy])
      exact hne (zeroSet_injOn ht hf hb hx hy heq.symm)
    have hD1 : D.card = 1 := by omega
    omega

/-- Main recovery theorem (Section 2 of `SimplexObstructions.md`):
Every minimal failure `P` with a failed simplex facet `F` is affinely equivalent as a marked pair
`(P, F)` to the standard coordinate model `(modelFinset Z, baseFinset ↥F)` for a family `Z` of
`k`-subsets of `↥F` (`k ≥ 2`) that covers `↥F`, has a disjoint pair, satisfies the
`{0, k-1}` pairwise intersection rule, and attains exact individual and simultaneous linear
extension cost `k`. -/
theorem recover_model_of_minimal_simplex {P F : Finset E}
    (hmin : MinimalFailure P) (hF : FailedSimplexFacet P F) :
    ∃ (k : ℕ) (Z : Finset (Finset F)),
      2 ≤ k ∧
      (∀ A ∈ Z, A.card = k) ∧
      (∀ i : F, ∃ A ∈ Z, i ∈ A) ∧
      (∃ A ∈ Z, ∃ B ∈ Z, Disjoint A B) ∧
      (∀ A ∈ Z, ∀ B ∈ Z, A ≠ B → Disjoint A B ∨ (A ∩ B).card = k - 1) ∧
      MarkedEquiv P F (modelFinset Z) (baseFinset F) ∧
      MinimalFailure (modelFinset Z) ∧
      FailedSimplexFacet (modelFinset Z) (baseFinset F) ∧
      (∀ a : ℝ, ((polytope P).LiftBound (vertices P) F a ↔ (k : ℝ) ≤ a) ∧
        ((polytope P).LinearLiftBound (vertices P) F a ↔ (k : ℝ) ≤ a)) := by
  let S := vertices P
  have ht := hmin.2.1
  have hf := hF.1
  have hloss : (polytope P).FirstLoss S F :=
    firstLoss_of_bad_facet ht hmin.2.2.2 hf hF.2.2
  obtain ⟨r, hb⟩ := ht.barycentric hf.1 hF.2.1
  obtain ⟨t, htV, ht0, ht1⟩ := ht hf
  obtain ⟨z₀, hz₀⟩ := Finset.sdiff_nonempty.mpr hf.2.1.2
  let k := (zeroSet F r z₀).card
  have hcost := hloss.simplex_cost ht hb hz₀
  have hk2 : 2 ≤ k := hcost.1
  have hcard_z : ∀ z ∈ S \ F, (zeroSet F r z).card = k := fun z hz =>
    hb.equal_zeros ht hf hz hz₀
  let Zof : E → Finset F := fun z => Finset.univ.filter fun i : F => r i.val z = 0
  have hZof_map : ∀ z, (Zof z).map (Function.Embedding.subtype _) = zeroSet F r z := by
    intro z
    ext x
    simp only [Finset.mem_map, Function.Embedding.coe_subtype, Zof, zeroSet,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨y, hy⟩, h0, rfl⟩; exact ⟨hy, h0⟩
    · rintro ⟨hx, h0⟩; exact ⟨⟨x, hx⟩, h0, rfl⟩
  have hZof_card : ∀ z ∈ S \ F, (Zof z).card = k := fun z hz => by
    rw [← Finset.card_map (Function.Embedding.subtype _), hZof_map z, hcard_z z hz]
  let Z : Finset (Finset F) := (S \ F).image Zof
  have hcard : ∀ A ∈ Z, A.card = k := by
    intro A hA
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hA
    exact hZof_card z hz
  have hcov : ∀ i : F, ∃ A ∈ Z, i ∈ A := by
    intro i
    obtain ⟨⟨x, hx, hrix⟩, _⟩ := minimal_bary_attains_zero_one hmin hF hb i.property
    exact ⟨Zof x, Finset.mem_image_of_mem Zof hx,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hrix⟩⟩
  have hdisj : ∃ A ∈ Z, ∃ B ∈ Z, Disjoint A B := by
    obtain ⟨x, hx, y, hy, hxy, _⟩ := hloss.simplex_witness ht hb
    refine ⟨Zof x, Finset.mem_image_of_mem Zof hx, Zof y, Finset.mem_image_of_mem Zof hy, ?_⟩
    rw [Finset.disjoint_left]
    intro i hix hiy
    have hx' : i.val ∈ zeroSet F r x :=
      Finset.mem_filter.mpr ⟨i.property, (Finset.mem_filter.mp hix).2⟩
    have hy' : i.val ∈ zeroSet F r y :=
      Finset.mem_filter.mpr ⟨i.property, (Finset.mem_filter.mp hiy).2⟩
    exact Finset.disjoint_left.mp hxy hx' hy'
  have hinter : ∀ A ∈ Z, ∀ B ∈ Z, A ≠ B → Disjoint A B ∨ (A ∩ B).card = k - 1 := by
    intro A hA B hB hAB
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
    have hxy : x ≠ y := fun h => hAB (by rw [h])
    rcases zeroSet_inter_dichotomy hloss ht hb hcard_z hx hy hxy with hd | hi
    · left
      rw [Finset.disjoint_left]
      intro i hix hiy
      exact Finset.disjoint_left.mp hd
        (Finset.mem_filter.mpr ⟨i.property, (Finset.mem_filter.mp hix).2⟩)
        (Finset.mem_filter.mpr ⟨i.property, (Finset.mem_filter.mp hiy).2⟩)
    · right
      have hmap_inter : ((Zof x ∩ Zof y).map (Function.Embedding.subtype _)) =
          zeroSet F r x ∩ zeroSet F r y := by
        rw [Finset.map_inter, hZof_map x, hZof_map y]
      rw [← Finset.card_map (Function.Embedding.subtype _), hmap_inter, hi]
  -- Construct the forward affine chart `φ : E →ᵃ[ℝ] (F → ℝ)` sending `i ↦ axis i` and `z ↦ negInd (Zof z)`.
  have hlin_ex (i : F) : ∃ l : E →ₗ[ℝ] ℝ, ∃ c : ℝ, ∀ z, r i.val z - t z = l z + c :=
    (affineSpace E).sub_mem (hb i.val i.property).1 htV
  choose l c hlc using hlin_ex
  let φ : E →ᵃ[ℝ] (F → ℝ) :=
    { toFun := fun z i => r i.val z - t z
      linear := LinearMap.pi l
      map_vadd' := by
        intro z v
        ext i
        simp only [vadd_eq_add, Pi.add_apply, LinearMap.pi_apply, hlc, map_add, add_assoc] }
  have hφ_base : ∀ i : F, φ i.val = axis i := by
    intro i
    ext j
    change r j.val i.val - t i.val = axis i j
    rw [ht0 i.val i.property, sub_zero, (hb j.val j.property).2.2 i.val i.property]
    simp only [axis]
    by_cases hji : j = i
    · subst hji; simp
    · have hval : j.val ≠ i.val := fun h => hji (Subtype.ext h)
      simp [hji, hval]
  have hφ_top : ∀ z ∈ S \ F, φ z = negInd (Zof z) := by
    intro z hz
    obtain ⟨hzS, hzf⟩ := Finset.mem_sdiff.mp hz
    ext i
    change r i.val z - t z = negInd (Zof z) i
    rw [ht1 z hzS hzf]
    simp only [negInd, Zof, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases (hb i.val i.property).2.1 z hzS with h0 | h1
    · simp [h0]
    · simp [h1]
  -- Common barycenter identity: `z + ∑ i ∈ Zof z, i.val` is independent of `z ∈ S \ F`.
  have hcommon : ∀ x ∈ S \ F, ∀ y ∈ S \ F,
      x + ∑ i ∈ Zof x, i.val = y + ∑ i ∈ Zof y, i.val := by
    intro x hx y hy
    by_contra hne
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.mpr hne)
    have hℓV : (fun z => ℓ z) ∈ (polytope P).V := ⟨ℓ, 0, fun _ => (add_zero _).symm⟩
    let v : E → ℝ := ∑ i ∈ F, ℓ i • r i
    have hvV : v ∈ (polytope P).V :=
      (polytope P).V.sum_mem fun i hi => (polytope P).V.smul_mem _ (hb i hi).1
    have hagree : ∀ j ∈ F, (fun z => ℓ z) j = v j := by
      intro j hj
      simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single_of_mem j hj
        (fun i hi hne' => by simp [(hb i hi).2.2 j hj, hne'])]
      simp [(hb j hj).2.2 j hj]
    obtain ⟨hxS, hxf⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyS, hyf⟩ := Finset.mem_sdiff.mp hy
    have hdiff := ht.equal_diff hf hxS hxf hyS hyf hℓV hvV hagree
    have hval (z) (hz : z ∈ S) : v z = (∑ i : F, ℓ i.val) - ∑ i ∈ Zof z, ℓ i.val := by
      have hsum : v z = ∑ i : F, ℓ i.val * r i.val z := by
        simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact (Finset.sum_coe_sort F (fun i => ℓ i * r i z)).symm
      rw [hsum]
      have hterm : ∀ i : F, ℓ i.val * r i.val z =
          ℓ i.val - (if i ∈ Zof z then ℓ i.val else 0) := by
        intro i
        simp only [Zof, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases (hb i.val i.property).2.1 z hz with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hval x hxS, hval y hyS] at hdiff
    rw [map_sub, map_add, map_add, map_sum, map_sum] at hℓ
    linarith
  -- Construct the explicit inverse affine map `ψ : (F → ℝ) →ᵃ[ℝ] E`.
  let ctr : E := ((k : ℝ) + 1)⁻¹ • (z₀ + ∑ i ∈ Zof z₀, i.val)
  let ψ : (F → ℝ) →ᵃ[ℝ] E :=
    { toFun := fun u => (∑ i : F, u i • (i.val - ctr)) + ctr
      linear := ∑ i : F, (LinearMap.proj (R := ℝ) (φ := fun _ : F => ℝ) i).smulRight (i.val - ctr)
      map_vadd' := by
        intro u v
        simp only [vadd_eq_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_assoc,
          LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply] }
  have hψ_base : ∀ i : F, ψ (axis i) = i.val := by
    intro i
    change (∑ j : F, axis i j • (j.val - ctr)) + ctr = i.val
    simp [axis, ite_smul]
  have hψ_top : ∀ z ∈ S \ F, ψ (negInd (Zof z)) = z := by
    intro z hz
    change (∑ i : F, negInd (Zof z) i • (i.val - ctr)) + ctr = z
    have hsum : ∑ i : F, negInd (Zof z) i • (i.val - ctr) =
        -∑ i ∈ Zof z, (i.val - ctr) := by
      have h1 : ∀ i : F, negInd (Zof z) i • (i.val - ctr) =
          if i ∈ Zof z then -(i.val - ctr) else 0 := by
        intro i
        unfold negInd
        split <;> simp
      rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_neg_distrib]
    have hctr_eq : ((k : ℝ) + 1) • ctr = z + ∑ i ∈ Zof z, i.val := by
      have hkpos : ((k : ℝ) + 1) ≠ 0 := by positivity
      simp only [ctr, smul_smul, mul_inv_cancel₀ hkpos, one_smul]
      exact (hcommon z hz z₀ hz₀).symm
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, hZof_card z hz,
      ← Nat.cast_smul_eq_nsmul ℝ]
    have hadd : (k : ℝ) • ctr + ctr = ((k : ℝ) + 1) • ctr := by
      rw [add_smul, one_smul]
    calc
      -(∑ i ∈ Zof z, i.val - (k : ℝ) • ctr) + ctr
          = -(∑ i ∈ Zof z, i.val) + ((k : ℝ) • ctr + ctr) := by abel
      _ = -(∑ i ∈ Zof z, i.val) + (z + ∑ i ∈ Zof z, i.val) := by rw [hadd, hctr_eq]
      _ = z := by abel
  -- Verify image equalities and mutual inverse identities on convex hulls.
  have himg_S : φ '' (S : Set E) = (modelFinset Z : Set (F → ℝ)) := by
    ext u
    simp only [Set.mem_image, Finset.mem_coe, mem_modelFinset_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases hzF : z ∈ F
      · exact Or.inl ⟨⟨z, hzF⟩, hφ_base ⟨z, hzF⟩⟩
      · have hzs : z ∈ S \ F := Finset.mem_sdiff.mpr ⟨hz, hzF⟩
        exact Or.inr ⟨Zof z, Finset.mem_image_of_mem Zof hzs, hφ_top z hzs⟩
    · rintro (⟨i, rfl⟩ | ⟨A, hA, rfl⟩)
      · exact ⟨i.val, hf.1.1 i.property, hφ_base i⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hA
        exact ⟨z, (Finset.mem_sdiff.mp hz).1, hφ_top z hz⟩
  have himg_F : φ '' (F : Set E) = (baseFinset F : Set (F → ℝ)) := by
    ext u
    simp only [Set.mem_image, Finset.mem_coe, baseFinset, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, (hφ_base ⟨z, hz⟩).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.val, i.property, hφ_base i⟩
  have hPQ : φ '' convexHull ℝ (P : Set E) = convexHull ℝ (modelFinset Z : Set (F → ℝ)) := by
    rw [← vertices_hull P, AffineMap.image_convexHull, himg_S]
  have hFG : φ '' convexHull ℝ (F : Set E) = convexHull ℝ (baseFinset F : Set (F → ℝ)) := by
    rw [AffineMap.image_convexHull, himg_F]
  have hψφ_S : ∀ z ∈ S, (ψ.comp φ) z = z := by
    intro z hz
    change ψ (φ z) = z
    by_cases hzF : z ∈ F
    · rw [hφ_base ⟨z, hzF⟩, hψ_base ⟨z, hzF⟩]
    · have hzs : z ∈ S \ F := Finset.mem_sdiff.mpr ⟨hz, hzF⟩
      rw [hφ_top z hzs, hψ_top z hzs]
  have hψφ : ∀ z ∈ convexHull ℝ (P : Set E), ψ (φ z) = z := by
    rw [← vertices_hull P]
    exact affineMap_fixes_hull (ψ.comp φ) hψφ_S
  have hQP : ψ '' convexHull ℝ (modelFinset Z : Set (F → ℝ)) = convexHull ℝ (P : Set E) := by
    rw [← hPQ, Set.image_image]
    exact (Set.image_congr hψφ).trans (Set.image_id _)
  have hGF : ψ '' convexHull ℝ (baseFinset F : Set (F → ℝ)) = convexHull ℝ (F : Set E) := by
    rw [← hFG, Set.image_image]
    have hψφF : ∀ z ∈ convexHull ℝ (F : Set E), ψ (φ z) = z := fun z hz =>
      hψφ z (convexHull_mono (hf.1.1.trans (fun w hw =>
        extremePoints_convexHull_subset (mem_vertices.mp hw))) hz)
    exact (Set.image_congr hψφF).trans (Set.image_id _)
  have hφψ : ∀ u ∈ convexHull ℝ (modelFinset Z : Set (F → ℝ)), φ (ψ u) = u := by
    rw [← hPQ]
    rintro _ ⟨z, hz, rfl⟩
    rw [hψφ z hz]
  have hmeq : MarkedEquiv P F (modelFinset Z) (baseFinset F) :=
    ⟨φ, ψ, hPQ, hQP, hFG, hGF, hψφ, hφψ⟩
  have htr := hmeq.transfer hf.1.1 (by rw [model_vertices hcard]; exact base_subset_model Z)
  exact ⟨k, Z, hk2, hcard, hcov, hdisj, hinter, hmeq,
    htr.1.mp hmin, htr.2.1.mp hF, hcost.2⟩

/-- Coordinate-space version in `Fin F.card → ℝ` (literally `ℝ^d` where `d = F.card`). -/
theorem recover_fin_model_of_minimal_simplex {P F : Finset E}
    (hmin : MinimalFailure P) (hF : FailedSimplexFacet P F) :
    ∃ (k : ℕ) (Z : Finset (Finset (Fin F.card))),
      2 ≤ k ∧
      (∀ A ∈ Z, A.card = k) ∧
      (∀ i : Fin F.card, ∃ A ∈ Z, i ∈ A) ∧
      (∃ A ∈ Z, ∃ B ∈ Z, Disjoint A B) ∧
      (∀ A ∈ Z, ∀ B ∈ Z, A ≠ B → Disjoint A B ∨ (A ∩ B).card = k - 1) ∧
      MarkedEquiv P F (modelFinset Z) (baseFinset (Fin F.card)) ∧
      MinimalFailure (modelFinset Z) ∧
      FailedSimplexFacet (modelFinset Z) (baseFinset (Fin F.card)) ∧
      (∀ a : ℝ, ((polytope P).LiftBound (vertices P) F a ↔ (k : ℝ) ≤ a) ∧
        ((polytope P).LinearLiftBound (vertices P) F a ↔ (k : ℝ) ≤ a)) := by
  obtain ⟨k, Z₀, hk2, hcard₀, hcov₀, hdisj₀, hinter₀, hmeq₀, _, _, hcost⟩ :=
    recover_model_of_minimal_simplex hmin hF
  let σ : F ≃ Fin F.card := (Fintype.equivFin F).trans (Equiv.cast (by simp))
  let Z : Finset (Finset (Fin F.card)) := Z₀.image (Finset.map σ.toEmbedding)
  have hcard : ∀ A ∈ Z, A.card = k := by
    intro A hA
    obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA
    rw [Finset.card_map, hcard₀ A₀ hA₀]
  have hcov : ∀ i : Fin F.card, ∃ A ∈ Z, i ∈ A := by
    intro i
    obtain ⟨A₀, hA₀, hi₀⟩ := hcov₀ (σ.symm i)
    exact ⟨A₀.map σ.toEmbedding, Finset.mem_image_of_mem _ hA₀,
      Finset.mem_map.mpr ⟨σ.symm i, hi₀, σ.apply_symm_apply i⟩⟩
  have hdisj : ∃ A ∈ Z, ∃ B ∈ Z, Disjoint A B := by
    obtain ⟨A₀, hA₀, B₀, hB₀, hAB⟩ := hdisj₀
    refine ⟨A₀.map σ.toEmbedding, Finset.mem_image_of_mem _ hA₀,
      B₀.map σ.toEmbedding, Finset.mem_image_of_mem _ hB₀, ?_⟩
    rw [Finset.disjoint_map]
    exact hAB
  have hinter : ∀ A ∈ Z, ∀ B ∈ Z, A ≠ B → Disjoint A B ∨ (A ∩ B).card = k - 1 := by
    intro A hA B hB hAB
    obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB
    have hne₀ : A₀ ≠ B₀ := fun h => hAB (by rw [h])
    rcases hinter₀ A₀ hA₀ B₀ hB₀ hne₀ with hd | hi
    · left; rwa [Finset.disjoint_map]
    · right; rw [← Finset.map_inter, Finset.card_map, hi]
  have hmeq : MarkedEquiv P F (modelFinset Z) (baseFinset (Fin F.card)) := by
    convert hmeq₀.trans (model_markedEquiv_reindex σ Z₀)
  have htr := hmeq.transfer hF.1.1.1 (by rw [model_vertices hcard]; exact base_subset_model Z)
  exact ⟨k, Z, hk2, hcard, hcov, hdisj, hinter, hmeq,
    htr.1.mp hmin, htr.2.1.mp hF, hcost⟩

end Recovery

#print axioms MarkedEquiv.transfer
#print axioms model_markedEquiv_reindex
#print axioms model_unique_up_to_perm
#print axioms minimal_bary_attains_zero_one
#print axioms zeroSet_injOn
#print axioms zeroSet_inter_dichotomy
#print axioms recover_model_of_minimal_simplex
#print axioms recover_fin_model_of_minimal_simplex
end Winter.Neon
