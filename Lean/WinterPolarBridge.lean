import WinterPolarSync
import WinterFaces

/-!
A geometric codimension-one obstruction contradicts the original finite
cloud condition and consequently the extension of intrinsic effects.
-/

noncomputable section
open Set Module Winter
open scoped Classical
namespace WinterPolar
variable {D E F : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem rank_strict {S J I : Finset D} (h : (polytope S).Ex I J)
    (hn : ¬ J ⊆ I) :
    finrank ℝ (vectorSpan ℝ (I : Set D)) < finrank ℝ (vectorSpan ℝ (J : Set D)) := by
  obtain ⟨hi,⟨p,hp⟩,u,⟨l,c,hl⟩,hz,hu⟩ := h
  obtain ⟨q,hq,hq'⟩ := Finset.not_subset.mp hn
  have hk : vectorSpan ℝ (I : Set D) ≤ LinearMap.ker l := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show p ∈ (I : Set D) from hp),
      Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    change l (x-p) = 0
    rw [map_sub]
    linarith [hl x,hl p,hz p hp,hz x hx]
  apply Submodule.finrank_lt_finrank_of_lt
  refine ⟨vectorSpan_mono ℝ (Finset.coe_subset.mpr hi),?_⟩
  intro hle
  have he : l (q-p) = 0 := hk (hle (vsub_mem_vectorSpan ℝ hq (hi hp)))
  rw [map_sub] at he
  linarith [hl p,hl q,hz p hp,hu q hq hq']

theorem maxFace_of_rank {S I J : Finset D} (h : (polytope S).Ex I J)
    (hr : finrank ℝ (vectorSpan ℝ (I : Set D)) + 1 =
      finrank ℝ (vectorSpan ℝ (J : Set D))) : (polytope S).MaxFace I J := by
  have hs : ¬J ⊆ I := by
    intro hs
    have he := Finset.Subset.antisymm h.1 hs
    rw [he] at hr
    omega
  refine ⟨h,⟨h.1,hs⟩,?_⟩
  intro G hg hg' hgj
  by_contra hn
  obtain ⟨_,hi,u,hu,hz,hp⟩ := h
  have h' : (polytope S).Ex I G :=
    ⟨hg',hi,u,hu,hz,fun x hx => hp x (hg.1 hx)⟩
  have h₁ := rank_strict h' hn
  have h₂ := rank_strict hg hgj.2
  omega

theorem no_obstruction {S : Finset D} (hc : (polytope S).model.Cover)
    {P : Set D} (h : IsExposed ℝ (convexHull ℝ (S : Set D)) P) :
    ¬obstruction P := by
  rintro ⟨Q,hq,he,hr,f,x,hx,y,hy,hsep⟩
  let T := (vertices S).filter (· ∈ P)
  obtain ⟨ht,ht'⟩ := reached_exposed h ⟨_,hx⟩
  change convexHull ℝ (T : Set D) = P at ht'
  rw [← ht'] at he hx hy hr
  let U := T.filter (· ∈ Q)
  have hu : (polytope S).Ex U T := cloud_ex_of_exposed S he hq
  have hu' : convexHull ℝ (U : Set D) = Q := exposed_hull he
  rw [← hu',← direction_affineSpan,← direction_affineSpan ℝ (convexHull ℝ (T : Set D)),
    affineSpan_convexHull,affineSpan_convexHull,direction_affineSpan,direction_affineSpan] at hr
  have hm := maxFace_of_rank hu hr
  obtain ⟨i,hi,hmin⟩ := T.exists_min_image (fun z => f z) (hu.2.1.mono hu.1)
  obtain ⟨j,hj,hmax⟩ := T.exists_max_image (fun z => f z) (hu.2.1.mono hu.1)
  have hl : convexHull ℝ (T : Set D) ⊆ {z | f i ≤ f z} :=
    convexHull_min (fun z hz => hmin z hz) (convex_halfSpace_ge f.toLinearMap.isLinear _)
  have hh : convexHull ℝ (T : Set D) ⊆ {z | f z ≤ f j} :=
    convexHull_min (fun z hz => hmax z hz) (convex_halfSpace_le f.toLinearMap.isLinear _)
  have hf : (fun z => f z) ∈ affineSpace D := ⟨f.toLinearMap,0,by simp⟩
  obtain ⟨k,hk,hk'⟩ := hc (show (polytope S).model.facet U T from ⟨ht,hm⟩)
    _ hf i hi j hj
  have hs := hsep k (Finset.mem_filter.mp hk).2
  exact hk'.elim (fun hk'' => hs.1.not_ge (hk''.trans (hl hx)))
    (fun hk'' => hs.2.not_ge ((hh hy).trans hk''))

/-- A pair of symmetric polar blocks, each carrying an exposed square
through the common point, is ruled out by effect extension on the hull. -/
theorem shared_squares_no_extension
    {A : Set (ℝ × E)} {B : Set (ℝ × F)} {S : Finset (ℝ × E × F)}
    {e : Bool → ℝ × E} {d : Bool → ℝ × F}
    (hS : convexHull ℝ (S : Set (ℝ × E × F)) = body A B)
    (sa : ∀ x ∈ A, -x ∈ A) (sb : ∀ y ∈ B, -y ∈ B)
    (ea : IsExposed ℝ A (square e)) (eb : IsExposed ℝ B (square d))
    (pa : ∃ x ∈ A, x ∉ square e) (pb : ∃ y ∈ B, y ∉ square d)
    (he : LinearIndependent ℝ e) (hd : LinearIndependent ℝ d) :
    ¬ExtendsEffects (body A B) := by
  obtain ⟨h,ho⟩ := shared_squares sa sb ea eb pa pb he hd
  intro hx
  rw [← hS] at h hx
  exact no_obstruction ((cover_iff_extendsEffects S).mpr hx) h ho

/-- Concrete two-block version with finite dual generating sets.
The identity defining the polar, the obstruction, and the failure of
the intrinsic extension property are all proved inside this implication. -/
theorem polar_sync_no_extension
    {A : Set (ℝ × E)} {B : Set (ℝ × F)}
    {e : Bool → ℝ × E} {d : Bool → ℝ × F}
    {T : Finset (ℝ × E)} {U : Finset (ℝ × F)}
    (ha : A = convexHull ℝ (T : Set (ℝ × E)))
    (hb : B = convexHull ℝ (U : Set (ℝ × F)))
    (sa : ∀ x ∈ A, -x ∈ A) (sb : ∀ y ∈ B, -y ∈ B)
    (ea : IsExposed ℝ A (square e)) (eb : IsExposed ℝ B (square d))
    (pa : ∃ x ∈ A, x ∉ square e) (pb : ∃ y ∈ B, y ∉ square d)
    (he : LinearIndependent ℝ e) (hd : LinearIndependent ℝ d) :
    ¬ExtendsEffects (polarPair (WinterSlices.sync (primal A) (primal B))) := by
  let S := (T.image (left F)) ∪ (U.image (right E))
  have hS : convexHull ℝ (S : Set (ℝ × E × F)) = body A B := by
    simp only [body,S,Finset.coe_union,Finset.coe_image,ha,hb]
    have leq := ((left F : ℝ × E →L[ℝ] ℝ × E × F).toLinearMap).image_convexHull
      (T : Set (ℝ × E))
    have req := ((right E : ℝ × F →L[ℝ] ℝ × E × F).toLinearMap).image_convexHull
      (U : Set (ℝ × F))
    change left F '' convexHull ℝ (T : Set (ℝ × E)) = convexHull ℝ (left F '' _) at leq
    change right E '' convexHull ℝ (U : Set (ℝ × F)) = convexHull ℝ (right E '' _) at req
    rw [leq,req,convexHull_convexHull_union_left,convexHull_convexHull_union_right]
  have ca : Convex ℝ A := ha ▸ convex_convexHull ℝ _
  have cb : Convex ℝ B := hb ▸ convex_convexHull ℝ _
  have ka : IsCompact A := ha ▸ T.finite_toSet.isCompact_convexHull ℝ
  have kb : IsCompact B := hb ▸ U.finite_toSet.isCompact_convexHull ℝ
  have za : 0 ∈ A := by
    obtain ⟨x,hx,_⟩ := pa
    simpa [smul_neg] using ca hx (sa x hx) (a := 1/2) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
  have zb : 0 ∈ B := by
    obtain ⟨x,hx,_⟩ := pb
    simpa [smul_neg] using cb hx (sb x hx) (a := 1/2) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
  rw [polar_sync ca cb ka kb za zb]
  exact shared_squares_no_extension hS sa sb ea eb pa pb he hd

#print axioms no_obstruction
#print axioms shared_squares_no_extension
#print axioms polar_sync_no_extension
end WinterPolar
