import WinterBlocks
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Set.Finite.Lemmas

/-!
Realizing the normalized homogeneous block coordinates in the actual polytopes.
An H/V presentation can use all the binary effects of a block. The H side need
only describe its mass-one slice. The proof derives separation, including in
the zero-mass directions, from a finite V side and this slice identity.
-/
noncomputable section
open scoped Classical
namespace WinterBlocks

/-- The functional indexed by `one` is the mass coordinate. The remaining
inequalities can repeat and include redundant effects. -/
structure Presentation {E J : Type*} [AddCommGroup E] [Module ℝ E]
    (B : Set E) (f : J → E →ₗ[ℝ] ℝ) (one : J) : Prop where
  finite : B.Finite
  nonempty : B.Nonempty
  upper : ∀ x ∈ B, ∀ j, f j x ≤ 1
  hull : ∀ x, x ∈ convexHull ℝ B ↔ f one x = 1 ∧ ∀ j, 0 ≤ f j x

namespace Presentation
variable {E J : Type*} [AddCommGroup E] [Module ℝ E]
  {B : Set E} {f : J → E →ₗ[ℝ] ℝ} {one : J}
  (H : Presentation B f one)

include H

theorem separates {u v : E} (h : ∀ j, f j u = f j v) : u = v := by
  by_contra hne
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.mpr hne)
  obtain ⟨a,ha,hm⟩ := B.exists_max_image g H.finite H.nonempty
  have hbound : convexHull ℝ B ⊆ {x | g x ≤ g a} :=
    convexHull_min (fun x hx => hm x hx) (convex_halfSpace_le g.isLinear (g a))
  have ha' := (H.hull a).mp (subset_convexHull ℝ B ha)
  have he (j : J) : f j (a + (u-v)) = f j a := by simp [h j]
  have hm' : a + (u-v) ∈ convexHull ℝ B :=
    (H.hull _).mpr ⟨(he one).trans ha'.1,fun j => (he j).symm ▸ ha'.2 j⟩
  have hh : g (a + (u-v)) ≤ g a := hbound hm'
  rw [map_add,hg] at hh
  linarith

theorem interval {x : E} (hx : x ∈ convexHull ℝ B) (j : J) :
    0 ≤ f j x ∧ f j x ≤ 1 := by
  have hbound : convexHull ℝ B ⊆ {u | f j u ≤ 1} :=
    convexHull_min (fun u hu => H.upper u hu j) (convex_halfSpace_le (f j).isLinear 1)
  exact ⟨((H.hull x).mp hx).2 j,hbound hx⟩

/-- A normalized binary vector of evaluations comes from an actual extreme
point. The generating set B need not have been irredundant. -/
theorem realize {p : E} (hp : f one p = 1) (hb : ∀ j, f j p = 0 ∨ f j p = 1) :
    p ∈ B ∧ p ∈ (convexHull ℝ B).extremePoints ℝ := by
  suffices h : p ∈ (convexHull ℝ B).extremePoints ℝ from
    ⟨extremePoints_convexHull_subset h,h⟩
  refine mem_extremePoints_iff_left.mpr ⟨(H.hull p).mpr ⟨hp,?_⟩,?_⟩
  · intro j
    rcases hb j with h | h <;> linarith
  rintro u hu v hv ⟨a,b,ha,hb',hab,he⟩
  apply H.separates
  intro j
  have h := congrArg (f j) he
  simp only [map_add,map_smul,smul_eq_mul] at h
  obtain ⟨hu0,hu1⟩ := H.interval hu j
  obtain ⟨hv0,hv1⟩ := H.interval hv j
  rcases hb j with h0 | h1
  · by_contra hh
    have hp' : 0 < f j u := lt_of_le_of_ne hu0 (fun h => hh (h.symm.trans h0.symm))
    linarith [mul_pos ha hp', mul_nonneg hb'.le hv0]
  · by_contra hh
    have hp' : f j u < 1 := lt_of_le_of_ne hu1 (h1 ▸ hh)
    linarith [mul_lt_mul_of_pos_left hp' ha,mul_le_mul_of_nonneg_left hv1 hb'.le]

end Presentation

namespace Data
variable {X I J : Type*} {E : I → Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
  {B : ∀ i, Set (E i)} {f : ∀ i, J → E i →ₗ[ℝ] ℝ}
  {p : X → ∀ i, E i} {M : Data X I J}
  (H : ∀ i, Presentation (B i) (f i) M.one)
  (coord : ∀ x i j, M.v x i j = f i j (p x i))

include H coord

theorem unit_difference {x y : X} {i : I} (h : M.mass x i - M.mass y i = 1) :
    p x i - p y i ∈ B i ∧ p x i - p y i ∈ (convexHull ℝ (B i)).extremePoints ℝ := by
  apply (H i).realize
  · rw [map_sub, ← coord, ← coord]
    exact h
  intro j
  rw [map_sub, ← coord, ← coord]
  exact M.positive_mass h j

/-- The cross-class case of Lemma 3, as an identity in the original product
space with the two summands certified to be vertices of their blocks. -/
theorem cross_difference {x y : X} {i k : I} (hik : i ≠ k)
    (hm : ∀ t, M.mass x t - M.mass y t = e i t - e k t) :
    ∃ u ∈ (convexHull ℝ (B i)).extremePoints ℝ,
    ∃ v ∈ (convexHull ℝ (B k)).extremePoints ℝ,
      p x - p y = Pi.single i u - Pi.single k v := by
  have hi : M.mass x i - M.mass y i = 1 := by simpa [e,hik] using hm i
  have hk : M.mass y k - M.mass x k = 1 := by
    have h := hm k
    simp [e,hik.symm] at h
    linarith
  refine ⟨_,(unit_difference H coord hi).2,_,(unit_difference H coord hk).2,?_⟩
  funext l
  by_cases hli : l = i
  · subst l
    simp [Pi.single_eq_of_ne hik]
  by_cases hlk : l = k
  · subst l
    simp [Pi.single_eq_of_ne hik.symm]
  have he : p x l = p y l := (H l).separates (fun j => by
    rw [← coord,← coord,(M.mixed hik hm).1 l hli hlk])
  simp [Pi.single_eq_of_ne hli,Pi.single_eq_of_ne hlk,he]

omit H coord in
theorem other_class {a b i : I} (hab : a ≠ b) {c : X → I}
    (ho : Function.Surjective c) : ∃ x, i ≠ c x := by
  by_cases h : i = a
  · obtain ⟨x,hx⟩ := ho b
    exact ⟨x,by rw [hx,h]; exact hab⟩
  obtain ⟨x,hx⟩ := ho a
  exact ⟨x,by rw [hx]; exact h⟩

/-- The common sign and translation supplied by the coordinate classification
are realized by one common translation in the actual ambient product. -/
theorem normal_vertices {a b : I} (hab : a ≠ b) (h : M.Normal) :
    ∃ (s : ℝ) (c : X → I) (w : ∀ i, E i) (q : ∀ x, E (c x)),
      (s = 1 ∨ s = -1) ∧ Function.Surjective c ∧
      (∀ x, q x ∈ (convexHull ℝ (B (c x))).extremePoints ℝ) ∧
      ∀ x, p x = w + s • Pi.single (c x) (q x) := by
  obtain ⟨s,c,v,hs,ho,hoff,hunit,_⟩ := h
  choose z hz using fun i => other_class (i := i) hab ho
  let w : ∀ i, E i := fun i => p (z i) i
  have he (i : I) : M.v (z i) i = v i := hoff (z i) i (hz i)
  have hm (x : X) : M.mass x (c x) - M.mass (z (c x)) (c x) = s := by
    rw [mass,mass,he]
    exact hunit x
  refine ⟨s,c,w,fun x => s • (p x (c x) - w (c x)),hs,ho,?_,?_⟩
  · intro x
    specialize hm x
    rcases hs with rfl | rfl
    · simp only [one_smul]
      exact (unit_difference H coord hm).2
    have hrev : M.mass (z (c x)) (c x) - M.mass x (c x) = 1 := by linarith
    simp only [neg_one_smul,neg_sub]
    exact (unit_difference H coord hrev).2
  intro x
  funext i
  by_cases hi : i = c x
  · subst i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_smul]
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> simp
    rw [hs2,one_smul,add_sub_cancel]
  simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne hi,smul_zero,add_zero]
  apply (H i).separates
  intro j
  change f i j (p x i) = f i j (p (z i) i)
  rw [← coord,← coord,hoff x i hi,he]

end Data

#print axioms Presentation.separates
#print axioms Presentation.realize
#print axioms Data.cross_difference
#print axioms Data.normal_vertices
end WinterBlocks
