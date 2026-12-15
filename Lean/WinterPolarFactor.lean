import WinterHannerShape
import WinterPolarProducts
import WinterCentralJoin

/-!
From a full Hanner body which has no nontrivial product decomposition
to an explicit product presentation of its polar, with the prescribed
height vertex. The output feeds directly into the two-square obstruction.
-/
noncomputable section
open Set Module WinterPolar
open scoped Classical Pointwise RealInnerProductSpace
namespace Winter
open Makai CentralJoin
variable {U E : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K P Q : Set U}

namespace PolarFactor

omit [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] in
private theorem trivial (h : ¬ P.Nontrivial) (h0 : (0:U) ∈ P) : P = {0} := by
  ext x
  exact ⟨fun hx => (show x = 0 from by_contra fun hn => h ⟨x,hx,0,h0,hn⟩),
    fun hx => (show x = 0 from hx).symm ▸ h0⟩

omit [FiniteDimensional ℝ U] in
theorem left_nontrivial (h : Submodule.span ℝ (P+Q) = ⊤)
    (h₀ : (0:U) ∈ P) (hq : Submodule.span ℝ Q ≠ ⊤) : P.Nontrivial := by
  by_contra hn
  rw [trivial hn h₀] at h
  exact hq (by simpa using h)

theorem polar_spans (hk : Hanner K) : Submodule.span ℝ (polar K) = ⊤ :=
  span_full ((polar_convex K).interior_nonempty_iff_affineSpan_eq_top.mp
    ⟨0,polar_zero_interior hk.central.compact.isBounded⟩)

theorem polar_sum (hk : Hanner K) (hf : Submodule.span ℝ K = ⊤)
    (hr : 1 < finrank ℝ U) (hn : ¬ ProductShape K) :
    2 < finrank ℝ U ∧ ∃ P Q : Set U, Hanner P ∧ Hanner Q ∧
      P.Nontrivial ∧ Q.Nontrivial ∧
      Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q) ∧ polar K = P + Q := by
  have hr' : 1 < Hanner.rank K := by rw [Hanner.rank,hf,finrank_top]; exact hr
  obtain ⟨hd,X,Y,hx,hy,hxn,hyn,hsep,he⟩ := hk.free_of_no_product hr' hn
  have hr'' : 2 < finrank ℝ U := by rw [Hanner.rank,hf,finrank_top] at hd; exact hd
  have hrep : Represents (⊤ : Submodule ℝ U) (X ∪ Y) :=
    (show Represents (⊤ : Submodule ℝ U) (convexHull ℝ (X ∪ Y)) by
      rw [← he]; exact Represents.full hf).of_hull
  have he' := hrep.free_dual hsep
  rw [← he,show relativePolar ⊤ K = polar K by simp [relativePolar]] at he'
  have hspan := polar_spans hk
  rw [he'] at hspan
  have hspan' := hspan
  rw [add_comm] at hspan'
  exact ⟨hr'',_,_,hx.relative_polar (hrep.left hsep),hy.relative_polar (hrep.right hsep),
    left_nontrivial hspan (relative_zero _ _) (relative_proper _ (hxn.exists_ne 0)),
    left_nontrivial hspan' (relative_zero _ _) (relative_proper _ (hyn.exists_ne 0)),
    hrep.disjoint_span,he'⟩

theorem subspace_generators (hp : Hanner P) (hpn : P.Nontrivial)
    (X : Submodule ℝ U) (hX : P ⊆ X) :
    ∃ S : Finset X, (convexHull ℝ (S : Set X)).Nontrivial ∧
      X.subtype '' convexHull ℝ (S : Set X) = P := by
  obtain ⟨T,ht⟩ := hp.central.hull
  have hf : (X.subtype ⁻¹' (T : Set U)).Finite :=
    T.finite_toSet.preimage (show InjOn X.subtype _ from Subtype.val_injective.injOn)
  have hm : (T : Set U) ⊆ range X.subtype := by
    intro x hx
    exact ⟨⟨x,hX (by rw [ht]; exact subset_convexHull ℝ _ hx)⟩,rfl⟩
  have he : X.subtype '' convexHull ℝ (hf.toFinset : Set X) = P := by
    rw [hf.coe_toFinset,X.subtype.image_convexHull,image_preimage_eq_of_subset hm,← ht]
  refine ⟨hf.toFinset,?_,he⟩
  rw [← he] at hpn
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,hne⟩ := hpn
  exact ⟨x,hx,y,hy,fun h => hne (congrArg X.subtype h)⟩

theorem sum_product (hp : Hanner P) (hq : Hanner Q) (hpn : P.Nontrivial) (hqn : Q.Nontrivial)
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q)) (hf : Submodule.span ℝ (P + Q) = ⊤) :
    ∃ (X Y : Submodule ℝ U) (e : (X × Y) ≃ₗ[ℝ] U) (S : Finset X) (T : Finset Y),
      (convexHull ℝ (S : Set X)).Nontrivial ∧ (convexHull ℝ (T : Set Y)).Nontrivial ∧
      e '' (convexHull ℝ (S : Set X) ×ˢ convexHull ℝ (T : Set Y)) = P + Q := by
  let X := Submodule.span ℝ P
  let Y := Submodule.span ℝ Q
  have htop : X ⊔ Y = ⊤ := by
    apply top_unique
    rw [← hf]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_add.mp hx
    exact Submodule.mem_sup.mpr ⟨p,Submodule.subset_span hp,q,Submodule.subset_span hq,rfl⟩
  let e := X.prodEquivOfIsCompl Y (IsCompl.of_eq hd.eq_bot htop)
  obtain ⟨S,hS,hS'⟩ := subspace_generators hp hpn X Submodule.subset_span
  obtain ⟨T,hT,hT'⟩ := subspace_generators hq hqn Y Submodule.subset_span
  refine ⟨X,Y,e,S,T,hS,hT,?_⟩
  apply Subset.antisymm
  · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact mem_add.mpr ⟨X.subtype x,hS' ▸ mem_image_of_mem _ hx,
      Y.subtype y,hT' ▸ mem_image_of_mem _ hy,rfl⟩
  intro z hz
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_add.mp hz
  rw [← hS'] at hp
  rw [← hT'] at hq
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨y,hy,rfl⟩ := hq
  exact ⟨(x,y),⟨hx,hy⟩,rfl⟩

omit [FiniteDimensional ℝ E] in
theorem block (C : U ≃ₗ[ℝ] ℝ × E) (hk : Hanner K) (hf : Submodule.span ℝ K = ⊤)
    (hr : 1 < finrank ℝ U) (hn : ¬ ProductShape K)
    (hv : IsExposed ℝ (C '' polar K) {(1,0)}) :
    ∃ (X Y : Submodule ℝ U) (e : (X × Y) ≃ₗ[ℝ] (ℝ × E)) (S : Finset X) (T : Finset Y),
      ProductBlock (C '' polar K) e S T := by
  obtain ⟨hr',P,Q,hp,hq,hpn,hqn,hd,he⟩ := polar_sum hk hf hr hn
  have hs := polar_spans hk
  obtain ⟨X,Y,e,S,T,hS,hT,he'⟩ := sum_product hp hq hpn hqn hd (he ▸ hs)
  have h0 : 0 ∈ C '' polar K := ⟨0,fun _ _ => by simp,map_zero _⟩
  refine ⟨X,Y,e.trans C,S,T,hS,hT,?_,?_,hv,?_⟩
  · rw [he,← he',image_image]
    rfl
  · rw [Hanner.span_of_zero h0]
    change 2 < finrank ℝ (Submodule.span ℝ (C.toLinearMap '' polar K))
    rw [← Submodule.map_span,hs,Submodule.map_top,C.range,finrank_top,← C.finrank_eq]
    exact hr'
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨-x,(hk.polar_of_span hf).central.symm _ hx,map_neg _ _⟩

#print axioms polar_sum
#print axioms sum_product
#print axioms block
end PolarFactor
end Winter


