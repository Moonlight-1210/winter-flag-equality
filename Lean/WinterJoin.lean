import WinterCloud
import WinterBlocks
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
From the covering test to actual two levels and the join-block data.
All vertical constancy statements are derived from maximality of a facet.
-/
noncomputable section
open scoped Classical
open AffineExtension WinterBlocks
namespace Winter.Cloud
variable {L I J : Type*} {A : Cloud L} {F E : Finset L}

theorem two_levels (hc : A.model.Cover) (hr : A.Reached E) (h : A.MaxFace F E) :
    ∃ m : ℝ, 0 < m ∧ ∀ i ∈ E, i ∉ F → A.slack F E i = m := by
  obtain ⟨k,hk,hmax⟩ := (E \ F).exists_max_image (A.slack F E)
    (Finset.sdiff_nonempty.mpr h.2.1.2)
  obtain ⟨hk,hkn⟩ := Finset.mem_sdiff.mp hk
  have hpos := (A.sl h).2.2 k hk hkn
  let m := A.slack F E k
  let v := m⁻¹ • A.slack F E
  have hv := A.V.smul_mem m⁻¹ (A.sl h).1
  have h1 : v k = 1 := inv_mul_cancel₀ hpos.ne'
  have h0 (i) (hi : i ∈ F) : v i = 0 := by simp [v,(A.sl h).2.1 i hi]
  have hp (i) (hi : i ∈ E) (hn : i ∉ F) : 0 < v i :=
    mul_pos (inv_pos.mpr hpos) ((A.sl h).2.2 _ hi hn)
  have he : Effect E v := by
    intro i hi
    by_cases hn : i ∈ F
    · simp [h0 i hn]
    exact ⟨(hp i hi hn).le, (mul_le_mul_of_nonneg_left (hmax i
      (Finset.mem_sdiff.mpr ⟨hi,hn⟩)) (inv_pos.mpr hpos).le).trans h1.le⟩
  have hx : A.model.Extreme E v := by
    intro g hg w hw eg ew heq
    have hz : ∀ i ∈ F, g i = 0 := by
      intro i hi
      have hi' := h.1.1 hi
      linarith [(eg i hi').1,(ew i hi').1,heq i hi',h0 i hi]
    obtain ⟨t,ht⟩ := A.proportional h hg hz
    have htk : t * m = 1 := by
      change t * A.slack F E k = 1
      linarith [ht k hk,(eg k hk).2,(ew k hk).2,heq k hk]
    have ht' : t = m⁻¹ := eq_inv_of_mul_eq_one_left htk
    intro i hi
    rw [ht i hi,ht']
    rfl
  refine ⟨m,hpos,?_⟩
  intro i hi hn
  have hit := (A.model.binary_of_cover hc hr v hv he hx i hi).resolve_left (hp i hi hn).ne'
  exact (inv_mul_eq_one₀ hpos.ne').mp hit |>.symm

abbrev Top (F E : Finset L) := {x // x ∈ E ∧ x ∉ F}

theorem agree_top (hc : A.model.Cover) (hr : A.Reached E) (h : A.MaxFace F E)
    {u : Func L} (hu : u ∈ A.V) (hz : ∀ j ∈ F, u j = 0) (x y : Top F E) :
    u x = u y := by
  obtain ⟨t,ht⟩ := A.proportional h hu hz
  obtain ⟨m,_,hm⟩ := two_levels hc hr h
  rw [ht x x.2.1,ht y y.2.1,hm x x.2.1 x.2.2,hm y y.2.1 y.2.2]

theorem top_values (hc : A.model.Cover) (hr : A.Reached E) (h : A.MaxFace F E)
    {u : Func L} (hu : u ∈ A.V) (hb : ∀ i ∈ F, u i = 0 ∨ u i = 1)
    (x y : Top F E) : u x - u y = -1 ∨ u x - u y = 0 ∨ u x - u y = 1 := by
  obtain ⟨t,ht⟩ := A.lift_binary hc hr h hu hb
  obtain ⟨m,_,hm⟩ := two_levels hc hr h
  have hx := ht x x.2.1
  have hy := ht y y.2.1
  rw [hm x x.2.1 x.2.2] at hx
  rw [hm y y.2.1 y.2.2] at hy
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact .inr (.inl (by linarith))
  · exact .inl (by linarith)
  · exact .inr (.inr (by linarith))
  · exact .inr (.inl (by linarith))

/-- A join coordinate presentation. The interval and complement conditions
refer only to the bottom. The full family separates points of the layer. -/
structure Blocks (A : Cloud L) (F E : Finset L) (I J : Type*) where
  q : I → J → Func L
  unit : J
  mem : ∀ i j, q i j ∈ A.V
  bin : ∀ z ∈ F, ∀ i j, q i j z = 0 ∨ q i j z = 1
  support : ∀ z ∈ F, ∃ i, q i unit z = 1 ∧ ∀ k, k ≠ i → ∀ l, q k l z = 0
  compl : ∀ i j, ∃ l, ∀ z ∈ F, q i l z = q i unit z - q i j z
  inj : ∀ x y : Top F E, (∀ i j, q i j x = q i j y) → x = y

namespace Blocks
variable (B : A.Blocks F E I J) (hc : A.model.Cover) (hr : A.Reached E) (h : A.MaxFace F E)
include hc hr h

theorem pairwise (x y : Top F E) (i k : I) (hi : i ≠ k) (j l : J) :
    B.q i j x - B.q i j y + (B.q k l x - B.q k l y) ≤ 1 := by
  have hb (z) (hz : z ∈ F) :
      (B.q i j + B.q k l) z = 0 ∨ (B.q i j + B.q k l) z = 1 := by
    obtain ⟨a,_,ha⟩ := B.support z hz
    by_cases he : i = a
    · subst a
      simpa [ha k hi.symm l] using B.bin z hz i j
    simpa [ha i he j] using B.bin z hz k l
  have hv := top_values hc hr h (A.V.add_mem (B.mem i j) (B.mem k l)) hb x y
  simp only [Pi.add_apply] at hv
  rcases hv with ht|ht|ht <;> linarith

theorem complements (i : I) (j : J) : ∃ l, ∀ x y : Top F E,
    B.q i l x - B.q i l y = (B.q i B.unit x - B.q i B.unit y) - (B.q i j x - B.q i j y) := by
  obtain ⟨l,hl⟩ := B.compl i j
  refine ⟨l,fun x y => ?_⟩
  have ht := agree_top hc hr h
    (A.V.sub_mem (B.mem i l) (A.V.sub_mem (B.mem i B.unit) (B.mem i j)))
    (by intro z hz; simp [hl z hz]) x y
  simp only [Pi.sub_apply] at ht
  linarith

variable [Fintype I]
theorem sum_eq (x y : Top F E) :
    (∑ i, B.q i B.unit x) = ∑ i, B.q i B.unit y := by
  have hm := A.V.sum_mem (t := Finset.univ) (fun i _ => B.mem i B.unit)
  have ht := agree_top hc hr h (A.V.sub_mem hm A.unit) (by
    intro z hz
    obtain ⟨i,hi,he⟩ := B.support z hz
    simp only [Pi.sub_apply,Pi.one_apply,Finset.sum_apply]
    rw [Finset.sum_eq_single i,hi,sub_self]
    · exact fun k _ hk => he k hk B.unit
    · simp) x y
  simpa [Finset.sum_apply] using ht

theorem separate (x y : Top F E) (hne : x ≠ y) :
    ∃ i j, B.q i j x - B.q i j y = 1 := by
  by_contra! hn
  have hle (i j) : B.q i j x ≤ B.q i j y := by
    rcases top_values hc hr h (B.mem i j) (fun z hz => B.bin z hz i j) x y with H|H|H
    · linarith
    · linarith
    exact (hn i j H).elim
  have hu := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ => hle i B.unit)).mp (B.sum_eq hc hr h x y)
  apply hne
  apply B.inj
  intro i j
  obtain ⟨l,hl⟩ := B.complements hc hr h i j
  linarith [hle i j,hle i l,hu i (Finset.mem_univ i),hl x y]

def data (hc : A.model.Cover) (hr : A.Reached E) (h : A.MaxFace F E) :
    Data (Top F E) I J where
  v x i j := B.q i j x
  one := B.unit
  integral x y i j := top_values hc hr h (B.mem i j) (fun z hz => B.bin z hz i j) x y
  pair := B.pairwise hc hr h
  complement := B.complements hc hr h
  sep := B.separate hc hr h

#print axioms two_levels
#print axioms top_values
#print axioms data
end Blocks
end Winter.Cloud
