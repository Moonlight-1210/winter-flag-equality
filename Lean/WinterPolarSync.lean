import WinterPolar
import WinterSlices
import Mathlib.Analysis.LocallyConvex.Separation

/-!
Intersection and polarity with one shared coordinate. Primal coordinates are
a scalar and continuous linear functionals on the remaining dual blocks.
The sets A and B are arbitrary compact convex dual bodies containing 0.
-/

noncomputable section
open Set WinterSlices
namespace WinterPolar
variable {X E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem compact_hull_pair {S T : Set X} (hs : Convex ℝ S) (ht : Convex ℝ T)
    (ks : IsCompact S) (kt : IsCompact T) (ns : S.Nonempty) (nt : T.Nonempty) :
    IsCompact (convexHull ℝ (S ∪ T)) := by
  rw [hs.convexHull_union ht ns nt]
  let b : ℝ × X × X → X := fun z => (1-z.1) • z.2.1 + z.1 • z.2.2
  have hb : Continuous b := by unfold b; fun_prop
  have he : convexJoin ℝ S T = b '' ((Icc (0:ℝ) 1) ×ˢ S ×ˢ T) := by
    ext z
    rw [mem_convexJoin]
    constructor
    · rintro ⟨x,hx,y,hy,a,c,ha,hc,hac,rfl⟩
      refine ⟨(c,x,y),⟨⟨hc,by change c ≤ 1; linarith⟩,hx,hy⟩,?_⟩
      change (1-c) • x + c • y = _
      rw [show 1-c=a by linarith]
    · rintro ⟨⟨c,x,y⟩,⟨⟨hc,hc'⟩,hx,hy⟩,rfl⟩
      exact ⟨x,hx,y,hy,1-c,c,sub_nonneg.mpr hc',hc,by ring,rfl⟩
  rw [he]
  exact (isCompact_Icc.prod (ks.prod kt)).image hb

theorem body_compact {A : Set (ℝ × E)} {B : Set (ℝ × F)}
    (ha : Convex ℝ A) (hb : Convex ℝ B) (ka : IsCompact A) (kb : IsCompact B)
    (na : A.Nonempty) (nb : B.Nonempty) : IsCompact (body A B) :=
  compact_hull_pair (ha.linear_image (left F).toLinearMap)
    (hb.linear_image (right E).toLinearMap)
    (ka.image (left F).continuous) (kb.image (right E).continuous) (na.image _) (nb.image _)

def primal (A : Set (ℝ × E)) : Set (ℝ × (E →L[ℝ] ℝ)) :=
  {z | ∀ x ∈ A, z.1*x.1 + z.2 x.2 ≤ 1}

def polarPair (P : Set (ℝ × (E →L[ℝ] ℝ) × (F →L[ℝ] ℝ))) : Set (ℝ × E × F) :=
  {x | ∀ z ∈ P, z.1*x.1 + z.2.1 x.2.1 + z.2.2 x.2.2 ≤ 1}

private def linearTest (z : ℝ × (E →L[ℝ] ℝ) × (F →L[ℝ] ℝ)) :
    (ℝ × E × F) →L[ℝ] ℝ :=
  ((z.1 • ContinuousLinearMap.id ℝ ℝ).coprod (z.2.1.coprod z.2.2))

private theorem test_apply (z : ℝ × (E →L[ℝ] ℝ) × (F →L[ℝ] ℝ)) (x : ℝ × E × F) :
    linearTest z x = z.1*x.1 + z.2.1 x.2.1 + z.2.2 x.2.2 := by
  change z.1*x.1 + (z.2.1 x.2.1 + z.2.2 x.2.2) = _
  rw [add_assoc]

private theorem test_surjective (f : (ℝ × E × F) →L[ℝ] ℝ) :
    ∃ z, ∀ x, linearTest z x = f x := by
  let u := f.comp ((ContinuousLinearMap.inr ℝ ℝ (E × F)).comp
    (ContinuousLinearMap.inl ℝ E F))
  let v := f.comp ((ContinuousLinearMap.inr ℝ ℝ (E × F)).comp
    (ContinuousLinearMap.inr ℝ E F))
  refine ⟨(f (1,0,0),u,v),?_⟩
  rintro ⟨t,x,y⟩
  rw [test_apply]
  change f (1,0,0)*t + f (0,x,0) + f (0,0,y) = _
  rw [mul_comm,← smul_eq_mul,← map_smul,← map_add,← map_add]
  simp

private theorem test_mem {A : Set (ℝ × E)} {B : Set (ℝ × F)}
    (z : ℝ × (E →L[ℝ] ℝ) × (F →L[ℝ] ℝ)) :
    z ∈ sync (primal A) (primal B) ↔ ∀ x ∈ body A B, linearTest z x ≤ 1 := by
  have hl (x : ℝ × E) : linearTest z (left F x) = z.1*x.1 + z.2.1 x.2 := by
    rw [test_apply]
    change z.1*x.1 + z.2.1 x.2 + z.2.2 0 = _
    rw [map_zero,add_zero]
  have hr (y : ℝ × F) : linearTest z (right E y) = z.1*y.1 + z.2.2 y.2 := by
    rw [test_apply]
    change z.1*y.1 + z.2.1 0 + z.2.2 y.2 = _
    rw [map_zero,add_zero]
  constructor
  · intro h
    have bound : body A B ⊆ {x | linearTest z x ≤ 1} := by
      apply convexHull_min _ (convex_halfSpace_le (linearTest z).toLinearMap.isLinear _)
      rintro _ (⟨x,hx,rfl⟩|⟨y,hy,rfl⟩)
      · exact (hl x).trans_le (h.1 x hx)
      · exact (hr y).trans_le (h.2 y hy)
    exact fun _ hx => bound hx
  · intro h
    exact ⟨fun x hx => (hl x).symm.trans_le
      (h _ (subset_convexHull ℝ _ (Or.inl ⟨x,hx,rfl⟩))),
      fun y hy => (hr y).symm.trans_le
      (h _ (subset_convexHull ℝ _ (Or.inr ⟨y,hy,rfl⟩)))⟩

/-- The polar of the fibre product is the hull of the embedded dual bodies. -/
theorem polar_sync {A : Set (ℝ × E)} {B : Set (ℝ × F)}
    (ha : Convex ℝ A) (hb : Convex ℝ B) (ka : IsCompact A) (kb : IsCompact B)
    (za : 0 ∈ A) (zb : 0 ∈ B) :
    polarPair (sync (primal A) (primal B)) = body A B := by
  ext x
  constructor
  · intro hx
    by_contra hn
    have kc := body_compact ha hb ka kb ⟨_,za⟩ ⟨_,zb⟩
    obtain ⟨f,c,hf,hc⟩ := geometric_hahn_banach_closed_point
      (show Convex ℝ (body A B) from convex_convexHull ℝ _) kc.isClosed hn
    have h0 : (0 : ℝ × E × F) ∈ body A B :=
      subset_convexHull ℝ _ (Or.inl ⟨0,za,map_zero _⟩)
    have hp : 0 < c := by simpa using hf _ h0
    obtain ⟨z,hz⟩ := test_surjective (c⁻¹ • f)
    have he (w) : linearTest z w = f w / c := by rw [hz]; simp [div_eq_mul_inv,mul_comm]
    have hmem : z ∈ sync (primal A) (primal B) := by
      apply (test_mem z).mpr
      exact fun y hy => (he y).trans_le ((div_le_one hp).mpr (hf y hy).le)
    exact hc.not_ge ((div_le_one hp).mp
      ((he x).symm.trans_le ((test_apply z x).trans_le (hx z hmem))))
  · exact fun hx z hz => (test_apply z x).symm.trans_le ((test_mem z).mp hz x hx)

#print axioms polar_sync
end WinterPolar
