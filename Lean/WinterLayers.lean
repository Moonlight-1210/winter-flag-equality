import WinterNegative
import WinterPositive
import WinterHannerFace

/-! The two orientations exhaust every bottom vertex. A join facet with
indecomposable summands gives a join, a prism, or a centrally symmetric
polytope. We use the literal geometric vertex set of the original hull. -/
noncomputable section
open scoped Pointwise Classical
open Set AffineExtension
namespace Winter
namespace Cloud
variable {L I : Type*} {A : Cloud L} {F S : Finset L}

def FullLayer (A : Cloud L) (F S : Finset L) : Prop :=
  ∃ (s : ℝ) (p : Top F S → L), (s = 1 ∨ s = -1) ∧
    (∀ x, p x ∈ F) ∧ (∀ z ∈ F, ∃ x, p x = z) ∧
    ∀ u ∈ A.V, ∀ x y : Top F S, u x - u y = s * (u (p x) - u (p y))

theorem Partition.full (P : A.Partition F I) [Fintype I] {a b : I} (hne : a ≠ b)
    (hi : ∀ i C, ¬ A.Detaches C (F.filter (fun x => P.part x = i)))
    (hc : A.model.Cover) (hr : A.Reached S) (h : A.MaxFace F S) :
    (∃ B, A.Detaches B S) ∨ A.FullLayer F S := by
  rcases P.dichotomy hc hr h hne with ⟨i,hb⟩ | ⟨s,p,hs,hp,ho,hd⟩
  · exact .inl ⟨_,hb⟩
  refine Or.inr ⟨s,p,hs,hp,?_,hd⟩
  rcases hs with rfl|rfl
  · exact P.positive_full hc hr h p hp ho (by simpa using hd) hne hi
  exact P.negative_full hne hc hr h hp ho (by simpa using hd) hi
end Cloud

open Cloud
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S F : Finset E}

theorem full_layer_geometry (h : (polytope S).MaxFace F (vertices S))
    (hl : (polytope S).FullLayer F (vertices S)) :
    ∃ s : ℝ, ∃ v : E, (s = 1 ∨ s = -1) ∧
      ((vertices S : Set E) \ (F : Set E)) = (fun x => v + s • x) '' (F : Set E) := by
  obtain ⟨s,p,hs,hp,ho,he⟩ := hl
  obtain ⟨y,hy⟩ := Finset.sdiff_nonempty.mpr h.2.1.2
  let z : Top F (vertices S) := ⟨y,Finset.mem_sdiff.mp hy⟩
  let v := z.val - s • p z
  have hd (x : Top F (vertices S)) : x.val = v + s • p x := by
    by_contra hn
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.mpr hn)
    have hm : (fun t => l t) ∈ (polytope S).V := ⟨l,0,by simp⟩
    have h0 := he _ hm x z
    dsimp only [v] at hl
    rw [map_sub,map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hl
    linarith
  refine ⟨s,v,hs,?_⟩
  ext x
  constructor
  · intro hx
    let t : Top F (vertices S) := ⟨x,hx⟩
    exact ⟨p t,hp t,(hd t).symm⟩
  rintro ⟨w,hw,rfl⟩
  obtain ⟨t,rfl⟩ := ho w hw
  dsimp only
  rw [← hd t]
  exact t.property

variable [FiniteDimensional ℝ E]

theorem segment_face (v : E) : HannerFace (convexHull ℝ ({0,v} : Set E)) := by
  let a := (1/2:ℝ) • v
  let f := AffineMap.const ℝ E a + AffineMap.id ℝ E
  let g := AffineMap.id ℝ E - AffineMap.const ℝ E a
  have hh := (HannerFace.of_hanner (Hanner.segment a)).affine_image f g
    (by intro x _; simp [f,g])
  have hp : f a = v := by
    change a + a = v
    rw [show a = (1/2:ℝ) • v from rfl,← add_smul]
    norm_num
  have hn : f (-a) = 0 := add_neg_cancel a
  rw [f.image_convexHull,image_insert_eq,image_singleton,hp,hn,pair_comm] at hh
  exact hh

#print axioms Cloud.Partition.full
#print axioms full_layer_geometry
#print axioms segment_face
end Winter

namespace Winter
open Cloud
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S F : Finset E}

def HasCenter (K : Set E) : Prop := ∃ v : E, ∀ x : E, x ∈ K → v - x ∈ K

theorem reflected_center (h : (polytope S).MaxFace F (vertices S))
    {v : E} (he : ((vertices S : Set E) \ (F : Set E)) =
      (fun x => v + (-1:ℝ) • x) '' (F : Set E)) :
    HasCenter (convexHull ℝ (S : Set E)) := by
  let f := AffineMap.const ℝ E v - AffineMap.id ℝ E
  have hsub : f '' (vertices S : Set E) ⊆ (vertices S : Set E) := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases hf : x ∈ F
    · have hm : f x ∈ ((vertices S : Set E) \ (F : Set E)) := by
        rw [he]
        exact ⟨x,hf,by simp [f,sub_eq_add_neg]⟩
      exact hm.1
    obtain ⟨y,hy,rfl⟩ := he.subset (show x ∈ ((vertices S : Set E) \ (F : Set E)) from ⟨hx,hf⟩)
    simpa [f,← sub_eq_add_neg] using (show y ∈ (vertices S : Set E) from h.1.1 hy)
  have hc := convexHull_mono (𝕜 := ℝ) hsub
  rw [← f.image_convexHull,vertices_hull] at hc
  exact ⟨v,fun _ hx => hc (mem_image_of_mem _ hx)⟩

variable [FiniteDimensional ℝ E]

theorem translated_prism (h : (polytope S).MaxFace F (vertices S))
    {v : E} (he : ((vertices S : Set E) \ (F : Set E)) =
      (fun x => v + (1:ℝ) • x) '' (F : Set E))
    (hf : HannerFace (convexHull ℝ (F : Set E))) :
    HannerFace (convexHull ℝ (S : Set E)) := by
  have hsum : (vertices S : Set E) = (F : Set E) + ({0,v} : Set E) := by
    calc
      (vertices S : Set E) = (F : Set E) ∪ ((vertices S : Set E) \ (F : Set E)) :=
        (union_sdiff_cancel (Finset.coe_subset.mpr h.1.1)).symm
      _ = _ := by
        rw [he]
        ext x
        rw [mem_add]
        constructor
        · rintro (hx|⟨z,hz,rfl⟩)
          · exact ⟨x,hx,0,by simp,add_zero x⟩
          exact ⟨z,hz,v,by simp,by simp [add_comm]⟩
        rintro ⟨z,hz,y,hy,rfl⟩
        rcases hy with rfl|hy
        · simpa using Or.inl (b := z ∈ (fun x => v+(1:ℝ) • x) '' (F : Set E)) hz
        obtain rfl : y = v := hy
        exact Or.inr ⟨z,hz,by simp [add_comm]⟩
  obtain ⟨u,hu,h0,hp⟩ := h.1.2.2
  obtain ⟨l,c,hl⟩ := (show u ∈ affineSpace E from hu)
  have hv : 0 < l v := by
    obtain ⟨z,hz⟩ := h.1.2.1
    have hm : v+z ∈ ((vertices S : Set E) \ (F : Set E)) := by
      rw [he]
      exact ⟨z,hz,by simp⟩
    have hh := hp _ hm.1 hm.2
    rw [hl,map_add] at hh
    linarith [hl z,h0 z hz]
  have hk : vectorSpan ℝ (F : Set E) ≤ LinearMap.ker l := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change l (x-y) = 0
    rw [map_sub]
    linarith [hl x,hl y,h0 x hx,h0 y hy]
  rw [← vertices_hull S,hsum,convexHull_add]
  apply hf.sum (segment_face v)
  rw [← direction_affineSpan,← direction_affineSpan,affineSpan_convexHull,affineSpan_convexHull,
    direction_affineSpan,direction_affineSpan,vectorSpan_pair_rev,vsub_eq_sub,sub_zero]
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hzt : l (t • v) = 0 := hk hx
  rw [map_smul,smul_eq_mul] at hzt
  rw [(mul_eq_zero.mp hzt).resolve_right hv.ne',zero_smul]

#print axioms reflected_center
#print axioms translated_prism
end Winter
