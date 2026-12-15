import WinterHannerFace
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.LinearAlgebra.AffineSpace.Restrict

/-!
For a finite convex hull every convex extreme subset is exposed. This
identifies the usual order of nonempty faces, defined by the open-segment
test, with the order used by the flag calculation.
-/
noncomputable section
open Set Module
open scoped Classical
namespace Winter
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K F : Set E}

/-- A nonempty convex face in the open-segment sense. -/
abbrev ConvexFace (K : Set E) :=
  {F : Set E // F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ K F}

def allFlagCount (K : Set E) := Nat.card (Flag (ConvexFace K))

variable [FiniteDimensional ℝ E]

/-- No closure of F is needed. A point of the parent body in the affine
span of F can be continued through a relative interior point of F. -/
theorem face_affineSpan_inter (hc : Convex ℝ F) (hf : IsExtreme ℝ K F)
    (hn : F.Nonempty) : K ∩ (affineSpan ℝ F : Set E) = F := by
  refine Subset.antisymm ?_ (fun x hx => ⟨hf.subset hx,mem_affineSpan ℝ hx⟩)
  rintro x ⟨hx,ha⟩
  obtain ⟨p,hp⟩ := hn.intrinsicInterior hc
  have hpf : p ∈ F := intrinsicInterior_subset hp
  obtain ⟨q,hq,rfl⟩ := mem_intrinsicInterior.mp hp
  by_cases he : (q:E) = x
  · exact he ▸ hpf
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  have hpos : 0 < ‖(q:E)-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let t := (ε/2)/‖(q:E)-x‖
  have ht : 0 < t := div_pos (half_pos hε) hpos
  let y : E := t • ((q:E)-x) + q
  have hy : y ∈ affineSpan ℝ F :=
    (affineSpan ℝ F).smul_vsub_vadd_mem t q.property ha q.property
  have hyf : y ∈ F := by
    apply hb (a := (⟨y,hy⟩ : affineSpan ℝ F))
    rw [Metric.mem_ball,Subtype.dist_eq]
    change dist (t • ((q:E)-x) + (q:E)) (q:E) < ε
    rw [dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    unfold t
    rw [div_mul_cancel₀ _ hpos.ne']
    exact half_lt_self hε
  apply hf.left_mem_of_mem_openSegment hx (hf.subset hyf) hpf
  have ht' : 0 < t+1 := by linarith
  refine ⟨t/(t+1),1/(t+1),div_pos ht ht',div_pos one_pos ht',?_,?_⟩
  · rw [← add_div,div_self ht'.ne']
  apply_fun ((t+1) • ·) using smul_right_injective E ht'.ne'
  dsimp only
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ ht'.ne',mul_div_cancel₀ _ ht'.ne',
    one_smul]
  unfold y
  rw [smul_sub,add_smul,one_smul]
  abel

omit [FiniteDimensional ℝ E] in
private theorem bounded_on_span {l : E →L[ℝ] ℝ} {r : ℝ}
    (h : ∀ x ∈ (affineSpan ℝ F : Set E), r < l x)
    {x p : E} (hx : x ∈ F) (hp : p ∈ F) : l x = l p := by
  by_contra hn
  let t := (r-l p)/(l x-l p)
  have hm := h _ ((affineSpan ℝ F).smul_vsub_vadd_mem t (mem_affineSpan ℝ hx)
    (mem_affineSpan ℝ hp) (mem_affineSpan ℝ hp))
  change r < l (t • (x-p) + p) at hm
  rw [map_add,map_smul,map_sub,smul_eq_mul] at hm
  unfold t at hm
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hn),sub_add_cancel] at hm
  exact lt_irrefl _ hm

/-- Separate the convex hull of the outside generators from the affine
span of the face. The separating functional is constant on this span. -/
theorem exposed_of_convex_extreme {S : Finset E} (hc : Convex ℝ F)
    (hf : IsExtreme ℝ (convexHull ℝ (S : Set E)) F) :
    IsExposed ℝ (convexHull ℝ (S : Set E)) F := by
  rcases F.eq_empty_or_nonempty with h0 | hn
  · rw [h0]
    exact isExposed_empty
  let K := convexHull ℝ (S : Set E)
  let T := S.filter (· ∉ F)
  let D := convexHull ℝ (T : Set E)
  let A := affineSpan ℝ F
  have hsub : D ⊆ K \ F := by
    apply convexHull_min _ (hf.convex_sdiff (convex_convexHull ℝ _))
    intro x hx
    obtain ⟨hx',hxf⟩ := Finset.mem_filter.mp hx
    exact ⟨subset_convexHull ℝ _ hx',hxf⟩
  have hd : Disjoint D (A : Set E) := by
    apply disjoint_left.mpr
    intro x hx ha
    apply (hsub hx).2
    rw [← face_affineSpan_inter hc hf hn]
    exact ⟨(hsub hx).1,ha⟩
  let _ : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace (E := E)
  obtain ⟨l,r,s,hl,hrs,hs⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) (T.finite_toSet.isCompact_convexHull ℝ)
    A.convex A.closed_of_finiteDimensional hd
  obtain ⟨p,hp⟩ := hn
  have hlt (x) (hx : x ∈ S) (hnx : x ∉ F) : l x < l p :=
    (hl x (subset_convexHull ℝ _ (Finset.mem_filter.mpr ⟨hx,hnx⟩))).trans
      (hrs.trans (hs p (mem_affineSpan ℝ hp)))
  have hmax : K ⊆ {x | l x ≤ l p} := by
    apply convexHull_min _ (convex_halfSpace_le l.toLinearMap.isLinear _)
    intro x hx
    by_cases h : x ∈ F
    · exact (bounded_on_span hs h hp).le
    exact (hlt x hx h).le
  let B := {x ∈ K | ∀ y ∈ K, l y ≤ l x}
  have he : IsExposed ℝ K B := fun _ => ⟨l,rfl⟩
  intro _
  refine ⟨l,Subset.antisymm ?_ ?_⟩
  · intro x hx
    exact ⟨hf.subset hx,fun y hy =>
      (show l y ≤ l p from hmax hy).trans_eq (bounded_on_span hs hx hp).symm⟩
  change B ⊆ F
  rw [← exposed_hull he]
  apply convexHull_min _ hc
  intro x hx
  have filter_mem (X : Set E) (z : E) (hz : z ∈ S.filter (· ∈ X)) :
      z ∈ S ∧ z ∈ X := Finset.mem_filter.mp hz
  obtain ⟨hx',hh⟩ := filter_mem B x hx
  exact by_contra fun hh' => (hlt x hx' hh').not_ge (hh.2 p (hf.subset hp))

theorem exposed_iff_convex_extreme {S : Finset E} :
    IsExposed ℝ (convexHull ℝ (S : Set E)) F ↔
      Convex ℝ F ∧ IsExtreme ℝ (convexHull ℝ (S : Set E)) F :=
  ⟨fun h => ⟨h.convex (convex_convexHull ℝ _),h.isExtreme⟩,
    fun h => exposed_of_convex_extreme h.1 h.2⟩

def allFaceIso (S : Finset E) :
    ConvexFace (convexHull ℝ (S : Set E)) ≃o ExposedFace (convexHull ℝ (S : Set E)) where
  toFun F := ⟨F.val,F.property.1,exposed_iff_convex_extreme.mpr F.property.2⟩
  invFun F := ⟨F.val,F.property.1,exposed_iff_convex_extreme.mp F.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def allFlagsEquiv (S : Finset E) :
    Flag (ConvexFace (convexHull ℝ (S : Set E))) ≃
      Flag (ExposedFace (convexHull ℝ (S : Set E))) :=
  Flag.map (allFaceIso S)

theorem finite_all_flags (S : Finset E) :
    Finite (Flag (ConvexFace (convexHull ℝ (S : Set E)))) := by
  let _ := finite_geometric_flags S
  exact Finite.of_equiv _ (allFlagsEquiv S).symm

omit [FiniteDimensional ℝ E] in
theorem HannerFace.iff_convex_face :
    HannerFace K ↔
    ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D)
      (_ : FiniteDimensional ℝ D) (A B : Set D) (f : D →ᵃ[ℝ] E) (g : E →ᵃ[ℝ] D),
      Hanner A ∧ Convex ℝ B ∧ IsExtreme ℝ A B ∧ B.Nonempty ∧ f '' B = K ∧
      ∀ x ∈ B, g (f x) = x := by
  constructor
  · rintro ⟨D,_,_,_,A,B,f,g,hA,hB,hn,he,hi⟩
    obtain ⟨S,hS⟩ := hA.central.hull
    have hconv : Convex ℝ A := by rw [hS]; exact convex_convexHull ℝ _
    exact ⟨D,_,_,inferInstance,A,B,f,g,hA,hB.convex hconv,hB.isExtreme,hn,he,hi⟩
  rintro ⟨D,_,_,_,A,B,f,g,hA,hc,hB,hn,he,hi⟩
  obtain ⟨S,hS⟩ := hA.central.hull
  rw [hS] at hB
  exact ⟨D,_,_,inferInstance,A,B,f,g,hA,by rw [hS]; exact exposed_of_convex_extreme hc hB,
    hn,he,hi⟩

theorem extendsEffects_iff_all_faces (S : Finset E) :
    ExtendsEffects (convexHull ℝ (S : Set E)) ↔
      ∀ (G : Set E) [Nonempty G], Convex ℝ G → IsExtreme ℝ (convexHull ℝ (S : Set E)) G →
        ∀ u : (affineSpan ℝ G) →ᵃ[ℝ] ℝ,
        (∀ x : G, u ⟨x,mem_affineSpan ℝ x.property⟩ ∈ Icc (0:ℝ) 1) →
        ∃ v ∈ affineSpace E, (∀ x : G, v x = u ⟨x,mem_affineSpan ℝ x.property⟩) ∧
          ∀ x ∈ convexHull ℝ (S : Set E), v x ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact fun h G _ hc hf => h G (exposed_of_convex_extreme hc hf)
  exact fun h G _ he => h G (he.convex (convex_convexHull ℝ _)) he.isExtreme

#print axioms face_affineSpan_inter
#print axioms exposed_iff_convex_extreme
#print axioms allFlagsEquiv
#print axioms HannerFace.iff_convex_face
#print axioms extendsEffects_iff_all_faces
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S : Finset E}

omit [MeasurableSpace E] [BorelSpace E] in
theorem allFlagCount_eq (S : Finset E) :
    allFlagCount (convexHull ℝ (S : Set E)) = flagCount (convexHull ℝ (S : Set E)) :=
  Nat.card_congr (allFlagsEquiv S)

theorem all_flag_inequality (hs : affineSpan ℝ (S : Set E) = ⊤) :
    W (convexHull ℝ (S : Set E)) ≤ allFlagCount (convexHull ℝ (S : Set E)) := by
  rw [allFlagCount_eq]
  exact flag_inequality hs

theorem all_flag_equality_iff (hs : affineSpan ℝ (S : Set E) = ⊤) :
    W (convexHull ℝ (S : Set E)) = allFlagCount (convexHull ℝ (S : Set E)) ↔
      ExtendsEffects (convexHull ℝ (S : Set E)) := by
  rw [allFlagCount_eq]
  exact flag_equality_iff hs

theorem HannerFace.all_flag_equality (h : HannerFace (convexHull ℝ (S : Set E)))
    (hs : affineSpan ℝ (S : Set E) = ⊤) :
    W (convexHull ℝ (S : Set E)) = allFlagCount (convexHull ℝ (S : Set E)) :=
  (all_flag_equality_iff hs).mpr h.extendsEffects

#print axioms all_flag_inequality
#print axioms all_flag_equality_iff
#print axioms HannerFace.all_flag_equality
end

section
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {B : Set D} {K : Set E}

private theorem extend_intrinsic_map [Nonempty B] (a : (affineSpan ℝ B) →ᵃ[ℝ] E) :
    ∃ f : D →ᵃ[ℝ] E, ∀ x : affineSpan ℝ B, f x = a x := by
  obtain ⟨l,hl⟩ := a.linear.exists_extend
  obtain ⟨p⟩ := (inferInstance : Nonempty (affineSpan ℝ B))
  refine ⟨l.toAffineMap + AffineMap.const ℝ D (a p - l p),?_⟩
  intro x
  have h := LinearMap.congr_fun hl (x -ᵥ p)
  rw [a.linearMap_vsub] at h
  change l ((x:D) - (p:D)) = a x - a p at h
  rw [map_sub] at h
  change l x + (a p - l p) = a x
  rw [← sub_eq_zero]
  calc
    _ = (l x - l p) - (a x - a p) := by abel
    _ = 0 := sub_eq_zero.mpr h

/-- The inverse requirement on the ambient maps is exactly an affine
equivalence of intrinsic spans identifying the two sets. -/
theorem affine_copy_iff [Nonempty B] [Nonempty K] :
    (∃ (f : D →ᵃ[ℝ] E) (g : E →ᵃ[ℝ] D), f '' B = K ∧ ∀ x ∈ B, g (f x) = x) ↔
    ∃ e : (affineSpan ℝ B) ≃ᵃ[ℝ] (affineSpan ℝ K),
      ∀ x : affineSpan ℝ B, (e x : E) ∈ K ↔ (x : D) ∈ B := by
  constructor
  · rintro ⟨f,g,he,hi⟩
    have he' : (affineSpan ℝ B).map f = affineSpan ℝ K := by
      rw [AffineSubspace.map_span,he]
    have hh : EqOn (g.comp f) (AffineMap.id ℝ D) B := fun x hx => hi x hx
    have hleft : LeftInvOn g f (affineSpan ℝ B : Set D) :=
      fun x hx => AffineMap.eqOn_affineSpan hh hx
    have hb : Function.Bijective (f.restrict he'.le) := by
      refine ⟨?_,AffineMap.restrict.surjective f he'⟩
      exact fun x y hxy => Subtype.ext (hleft.injOn x.property y.property
        (congrArg Subtype.val hxy))
    refine ⟨AffineEquiv.ofBijective hb,?_⟩
    intro x
    change f x ∈ K ↔ (x : D) ∈ B
    rw [← he]
    constructor
    · rintro ⟨y,hy,hy'⟩
      exact hleft.injOn (mem_affineSpan ℝ hy) x.property hy' ▸ hy
    exact fun hx => mem_image_of_mem f hx
  rintro ⟨e,he⟩
  obtain ⟨f,hf⟩ := extend_intrinsic_map ((affineSpan ℝ K).subtype.comp e.toAffineMap)
  obtain ⟨g,hg⟩ := extend_intrinsic_map ((affineSpan ℝ B).subtype.comp e.symm.toAffineMap)
  have hf' (x : affineSpan ℝ B) : f x = (e x : E) := hf x
  have hg' (y : affineSpan ℝ K) : g y = (e.symm y : D) := hg y
  refine ⟨f,g,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      let p : affineSpan ℝ B := ⟨x,mem_affineSpan ℝ hx⟩
      change f p ∈ K
      rw [hf']
      exact (he p).mpr hx
    intro hy
    let q : affineSpan ℝ K := ⟨y,mem_affineSpan ℝ hy⟩
    refine ⟨e.symm q,(he _).mp ?_,?_⟩
    · rw [e.apply_symm_apply]
      exact hy
    rw [hf',e.apply_symm_apply]
  intro x hx
  let p : affineSpan ℝ B := ⟨x,mem_affineSpan ℝ hx⟩
  change g (f p) = _
  rw [hf',hg',e.symm_apply_apply]

theorem HannerFace.iff_intrinsic [Nonempty K] :
    HannerFace K ↔
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U)
      (_ : FiniteDimensional ℝ U) (A : Set U) (_ : Hanner A) (B : ConvexFace A),
      let _ := B.property.1.to_subtype
      ∃ e : (affineSpan ℝ B.val) ≃ᵃ[ℝ] (affineSpan ℝ K),
        ∀ x : affineSpan ℝ B.val, (e x : E) ∈ K ↔ (x : U) ∈ B.val := by
  rw [HannerFace.iff_convex_face]
  constructor
  · rintro ⟨U,_,_,_,A,B,f,g,ha,hc,hb,hn,he,hi⟩
    let _ := hn.to_subtype
    exact ⟨U,_,_,inferInstance,A,ha,⟨B,hn,hc,hb⟩,
      (affine_copy_iff (B := B) (K := K)).mp ⟨f,g,he,hi⟩⟩
  rintro ⟨U,_,_,_,A,ha,B,he⟩
  let _ := B.property.1.to_subtype
  obtain ⟨f,g,hi,hj⟩ := (affine_copy_iff (B := B.val) (K := K)).mpr he
  exact ⟨U,_,_,inferInstance,A,B.val,f,g,ha,B.property.2.1,B.property.2.2,B.property.1,hi,hj⟩

#print axioms affine_copy_iff
#print axioms HannerFace.iff_intrinsic
end
end Winter
