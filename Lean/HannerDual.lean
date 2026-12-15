import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite-dimensional dual argument for the symmetric equality case.
A centrally symmetric polytope is encoded by the finitely many linear
inequalities at vertices of the polar. The only geometric input to
the separation theorem is preservation of the range on each polar face.
-/
noncomputable section
open scoped Classical
namespace HannerDual

variable {V I : Type*} [AddCommGroup V] [Module ℝ V] [Fintype I]

structure Model (V I : Type*) [AddCommGroup V] [Module ℝ V] where
  L : I → V →ₗ[ℝ] ℝ
  sym : ∀ i, ∃ j, ∀ v, L j v = -L i v
  bounded : ∀ d : V, d ≠ 0 → ∃ i, 0 < L i d

namespace Model
variable (M : Model V I)

def P : Set V := {v | ∀ i, M.L i v ≤ 1}
def face (a : V) : Set V := {z | z ∈ M.P ∧ ∀ i, M.L i a = 1 → M.L i z = 1}
def active (a : V) : Prop := ∃ i, M.L i a = 1

/-- For every boundary point a, the values of x on the polar face
exposed by a extend to an affine functional on the entire polar with
the same range. No disjointness assumption is part of this input. -/
def Extends : Prop :=
  ∀ a ∈ M.P, M.active a → ∀ x ∈ M.P, ∃ u : V, ∃ c : ℝ,
    (∀ i, M.L i a = 1 → M.L i u + c = M.L i x) ∧
    (∀ j, ∃ i, M.L i a = 1 ∧ M.L i x ≤ M.L j u + c) ∧
    (∀ j, M.L j u + c ≤ 1)

omit [Fintype I] in theorem lower {v : V} (hv : v ∈ M.P) (i : I) : -1 ≤ M.L i v := by
  obtain ⟨j,hj⟩ := M.sym i
  linarith [hv j,hj v]

omit [Fintype I] in theorem descent {a x : V} (he : M.Extends) (ha : a ∈ M.P) (hx : x ∈ M.P)
    (ha' : M.active a) (had : a ∉ M.face x)
    (hno : ∀ j, M.L j x = 1 → -1 < M.L j a) :
    ∃ d : V, d ≠ 0 ∧ (∀ i, M.L i a = 1 → M.L i d = 0) ∧
      ∀ j, M.L j x = 1 → 0 ≤ M.L j d := by
  obtain ⟨u,c,hagree,hlo,hhi⟩ := he a ha ha' x hx
  let d := x - u - c • a
  have hd (j : I) : M.L j d = M.L j x - M.L j u - c * M.L j a := by
    simp [d]
  have hneg (j : I) : M.L j u - c < 1 := by
    obtain ⟨j',hj'⟩ := M.sym j
    obtain ⟨i,hi,hle⟩ := hlo j'
    obtain ⟨i',hi'⟩ := M.sym i
    have hxi : -1 < M.L i x := by
      by_contra! h
      have heq : M.L i' x = 1 := by linarith [hi' x,M.lower hx i]
      linarith [hno i' heq,hi' a]
    linarith [hj' u]
  have hstrict (j : I) (hj : M.L j x = 1) (hlt : M.L j a < 1) : 0 < M.L j d := by
    rw [hd j,hj]
    rcases lt_or_ge 0 c with hp | hp
    · linarith [hhi j,mul_lt_mul_of_pos_left hlt hp]
    · linarith [hneg j,mul_le_mul_of_nonpos_left (M.lower ha j) hp]
  have hne : d ≠ 0 := by
    intro hz
    apply had
    refine ⟨ha,fun j hj => ?_⟩
    apply (ha j).eq_of_not_lt
    intro hlt
    have h := hstrict j hj hlt
    simp [hz] at h
  refine ⟨d,hne,?_,?_⟩
  · intro i hi
    rw [hd i,hi]
    linarith [hagree i hi]
  intro j hj
  rcases (ha j).eq_or_lt with h | h
  · rw [hd j,h,hj]
    linarith [hhi j]
  · exact (hstrict j hj h).le

def inactive (a : V) : Finset I := Finset.univ.filter fun i => M.L i a < 1

/-- Move along a tangent direction until at least one new inequality
is tight. Boundedness prevents the direction from escaping to infinity. -/
theorem reach_face {a d : V} (ha : a ∈ M.P) (hd : d ≠ 0)
    (ht : ∀ i, M.L i a = 1 → M.L i d = 0) :
    ∃ t : ℝ, 0 < t ∧ a + t • d ∈ M.P ∧
      M.inactive (a + t • d) ⊂ M.inactive a := by
  let S := Finset.univ.filter fun i => 0 < M.L i d
  obtain ⟨v,hv⟩ := M.bounded d hd
  have hS : S.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image (fun i => (1 - M.L i a) / M.L i d) hS
  let t := (1 - M.L j a) / M.L j d
  have hjd := (Finset.mem_filter.mp hj).2
  have hja : M.L j a < 1 := lt_of_le_of_ne (ha j) (fun h => hjd.ne' (ht j h))
  have ht' : 0 < t := div_pos (sub_pos.mpr hja) hjd
  have hh (i : I) : M.L i (a + t • d) = M.L i a + t * M.L i d := by simp
  refine ⟨t,ht',?_,?_⟩
  · intro i
    rw [hh]
    by_cases hi : 0 < M.L i d
    · have h : t ≤ (1 - M.L i a) / M.L i d := hmin i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
      linarith [(le_div_iff₀ hi).mp h]
    · linarith [ha i,mul_nonpos_of_nonneg_of_nonpos ht'.le (le_of_not_gt hi)]
  constructor
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    apply lt_of_le_of_ne (ha i)
    intro he
    rw [hh,ht i he] at hi'
    linarith
  · intro hs
    have h : j ∈ M.inactive a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hja⟩
    have h' := (Finset.mem_filter.mp (hs h)).2
    rw [hh] at h'
    have hmul : t * M.L j d = 1 - M.L j a := div_mul_cancel₀ _ hjd.ne'
    linarith

/-- Every pair of disjoint exposed faces lies in opposite supporting
hyperplanes. The hypotheses ha' and hx' just say a and x lie on the
boundary. The argument is by strict decrease of the inactive constraints. -/
theorem opposite {a x : V} (he : M.Extends) (ha : a ∈ M.P) (hx : x ∈ M.P)
    (ha' : M.active a) (hx' : M.active x)
    (hdis : Disjoint (M.face a) (M.face x)) :
    ∃ j, M.L j x = 1 ∧ M.L j a = -1 := by
  by_contra! hbad
  have hno : ∀ j, M.L j x = 1 → -1 < M.L j a :=
    fun j hj => lt_of_le_of_ne (M.lower ha j) (hbad j hj).symm
  have hna : a ∉ M.face x := Set.disjoint_left.mp hdis ⟨ha,fun _ h => h⟩
  obtain ⟨d,hd,ht,hdx⟩ := M.descent he ha hx ha' hna hno
  obtain ⟨t,ht',hb,hsmall⟩ := M.reach_face ha hd ht
  have hsub (i : I) (hi : M.L i a = 1) : M.L i (a + t • d) = 1 := by
    simp [ht i hi,hi]
  have hba : M.face (a + t • d) ⊆ M.face a :=
    fun _ hz => ⟨hz.1,fun i hi => hz.2 i (hsub i hi)⟩
  have hb' : M.active (a + t • d) := by
    obtain ⟨i,hi⟩ := ha'
    exact ⟨i,hsub i hi⟩
  obtain ⟨j,hj,hopp⟩ := opposite he hb hx hb' hx' (Disjoint.mono_left hba hdis)
  simp only [map_add,map_smul,smul_eq_mul] at hopp
  linarith [hno j hj,mul_nonneg ht'.le (hdx j hj)]
termination_by (M.inactive a).card
decreasing_by exact Finset.card_lt_card hsmall


def val (u : V) (c : ℝ) (i : I) : ℝ := M.L i u + c

/-- The finite dual extremal-pair condition on one facet inclusion.
There is a linear form exposing F in E and no linear objective whose
range on F is strictly bracketed by two values on E. -/
def CoverStep (F E : Finset I) : Prop :=
  F ⊂ E ∧
  (∃ p : V, ∃ b : ℝ, (∀ i ∈ F, M.val p b i = 0) ∧
    ∀ i ∈ E, i ∉ F → 0 < M.val p b i) ∧
  ∀ u : V, ∀ c : ℝ, ∀ i ∈ E, ∀ j ∈ E,
    ∃ k ∈ F, M.val u c k ≤ M.val u c i ∨ M.val u c j ≤ M.val u c k

/-- Saturated chains of face vertex sets are examples when every
facet of every positive-dimensional polar face meets one of the extremes. -/
inductive Chain (M : Model V I) : Finset I → Prop
  | top : Chain M Finset.univ
  | step {F E : Finset I} : M.CoverStep F E → Chain M E → Chain M F

omit [Fintype I] in
theorem extend_step {F E : Finset I} (h : M.CoverStep F E) (u : V) (c m : ℝ)
    (hb : ∀ i ∈ F, m ≤ M.val u c i ∧ M.val u c i ≤ 1) :
    ∃ v : V, ∃ b : ℝ, (∀ i ∈ F, M.val v b i = M.val u c i) ∧
      ∀ i ∈ E, m ≤ M.val v b i ∧ M.val v b i ≤ 1 := by
  obtain ⟨hsub,⟨p,d,hp0,hpp⟩,hcov⟩ := h
  let A (i : I) := (m - M.val u c i)/M.val p d i
  let B (i : I) := (1 - M.val u c i)/M.val p d i
  have hadd (s : ℝ) (i : I) :
      M.val (u + s • p) (c + s*d) i = M.val u c i + s * M.val p d i := by
    simp only [val,map_add,map_smul,smul_eq_mul]
    ring
  obtain ⟨i,hi,hmax⟩ := (E \ F).exists_max_image A (Finset.sdiff_nonempty.mpr hsub.2)
  obtain ⟨hie,hif⟩ := Finset.mem_sdiff.mp hi
  have hjbound (j : I) (hje : j ∈ E) (hjf : j ∉ F) : A i ≤ B j := by
    by_contra! hlt
    obtain ⟨s,hbs,hsa⟩ := exists_between hlt
    have hlow : M.val u c i + s*M.val p d i < m := by
      linarith [(lt_div_iff₀ (hpp i hie hif)).mp hsa]
    have hhigh : 1 < M.val u c j + s*M.val p d j := by
      linarith [(div_lt_iff₀ (hpp j hje hjf)).mp hbs]
    obtain ⟨k,hk,hk'⟩ := hcov (u + s • p) (c + s*d) i hie j hje
    simp only [hadd,hp0 k hk,mul_zero,add_zero] at hk'
    rcases hk' with hh | hh <;> linarith [(hb k hk).1,(hb k hk).2]
  refine ⟨u + A i • p,c + A i*d, ?_, ?_⟩
  · intro j hj
    rw [hadd,hp0 j hj,mul_zero,add_zero]
  intro j hje
  rw [hadd]
  by_cases hj : j ∈ F
  · rw [hp0 j hj,mul_zero,add_zero]
    exact hb j hj
  have h1 := (div_le_iff₀ (hpp j hje hj)).mp
    (hmax j (Finset.mem_sdiff.mpr ⟨hje,hj⟩))
  have h2 := (le_div_iff₀ (hpp j hje hj)).mp (hjbound j hje hj)
  constructor <;> linarith

theorem extend_chain {F : Finset I} (h : M.Chain F) (u : V) (c m : ℝ)
    (hb : ∀ i ∈ F, m ≤ M.val u c i ∧ M.val u c i ≤ 1) :
    ∃ v : V, ∃ b : ℝ, (∀ i ∈ F, M.val v b i = M.val u c i) ∧
      ∀ i, m ≤ M.val v b i ∧ M.val v b i ≤ 1 := by
  induction h generalizing u c with
  | top =>
    exact ⟨u,c,fun _ _ => rfl,fun i => hb i (Finset.mem_univ i)⟩
  | step hstep _ ih =>
    obtain ⟨v,d,hv,hv'⟩ := M.extend_step hstep u c m hb
    obtain ⟨w,b,hw,hw'⟩ := ih v d hv'
    exact ⟨w,b,fun i hi => (hw i (hstep.1.1 hi)).trans (hv i hi),hw'⟩

def tight (a : V) : Finset I := Finset.univ.filter (fun i => M.L i a = 1)

def CoveredPolar : Prop := ∀ a ∈ M.P, M.active a → M.Chain (M.tight a)

theorem extension_of_cover (h : M.CoveredPolar) : M.Extends := by
  intro a ha ha' x hx
  have hne : (M.tight a).Nonempty := by
    obtain ⟨i,hi⟩ := ha'
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := (M.tight a).exists_min_image (fun j => M.L j x) hne
  have h0 : ∀ j ∈ M.tight a, M.L i x ≤ M.val x 0 j ∧ M.val x 0 j ≤ 1 :=
    fun j hj => by simpa [val] using And.intro (hmin j hj) (hx j)
  obtain ⟨v,b,hv,hv'⟩ := M.extend_chain (h a ha ha') x 0 (M.L i x) h0
  refine ⟨v,b,?_,?_,?_⟩
  · intro j hj
    simpa [val] using hv j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  · exact fun j => ⟨i,(Finset.mem_filter.mp hi).2,(hv' j).1⟩
  · exact fun j => (hv' j).2

/-- Main finite geometric implication: the polar extremal-pair condition
along face chains implies opposite supporting hyperplanes for every pair
of disjoint exposed faces on the primal side. -/
theorem hanner_condition (h : M.CoveredPolar) {a x : V}
    (ha : a ∈ M.P) (hx : x ∈ M.P) (ha' : M.active a) (hx' : M.active x)
    (hdis : Disjoint (M.face a) (M.face x)) :
    ∃ j, (∀ z ∈ M.face x, M.L j z = 1) ∧ (∀ z ∈ M.face a, M.L j z = -1) := by
  obtain ⟨j,hjx,hja⟩ := M.opposite (M.extension_of_cover h) ha hx ha' hx' hdis
  refine ⟨j,fun z hz => hz.2 j hjx,?_⟩
  intro z hz
  obtain ⟨k,hk⟩ := M.sym j
  have hka : M.L k a = 1 := by linarith [hk a]
  linarith [hz.2 k hka,hk z]

#print axioms descent
#print axioms reach_face
#print axioms opposite
#print axioms extend_step
#print axioms extend_chain
#print axioms extension_of_cover
#print axioms hanner_condition
end Model
end HannerDual

