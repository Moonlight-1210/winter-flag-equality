import AffineEffects
import Mathlib.Data.Finset.Powerset

/-!
The vertices of a finite configuration are given with an exposing objective
for each vertex. Facets are maximal proper nonempty exposed subsets.
No rank or incident-normal spanning axiom is required.
-/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter

structure Cloud (L : Type*) where
  V : Submodule ℝ (Func L)
  unit : (1 : Func L) ∈ V
  P : Finset L
  exposed : ∀ x ∈ P, ∃ u ∈ V, u x = 0 ∧ ∀ y ∈ P, y ≠ x → 0 < u y

namespace Cloud
variable {L : Type*} (A : Cloud L)

def Ex (F E : Finset L) : Prop :=
  F ⊆ E ∧ F.Nonempty ∧ ∃ u ∈ A.V, (∀ i ∈ F, u i = 0) ∧ ∀ i ∈ E, i ∉ F → 0 < u i

def MaxFace (F E : Finset L) : Prop :=
  A.Ex F E ∧ F ⊂ E ∧ ∀ G, A.Ex G E → F ⊆ G → G ⊂ E → G ⊆ F

inductive Reached : Finset L → Prop
  | root : Reached A.P
  | step {E F} : Reached E → A.MaxFace F E → Reached F

theorem inside {E} (h : A.Reached E) : E ⊆ A.P := by
  induction h with
  | root => exact Finset.Subset.refl _
  | step _ hf ih => exact Finset.Subset.trans hf.1.1 ih

def slack (F E : Finset L) : Func L :=
  if h : A.MaxFace F E then Classical.choose h.1.2.2 else 0

theorem sl {F E} (h : A.MaxFace F E) :
    A.slack F E ∈ A.V ∧ (∀ i ∈ F, A.slack F E i = 0) ∧
      ∀ i ∈ E, i ∉ F → 0 < A.slack F E i := by
  rw [slack, dif_pos h]
  exact Classical.choose_spec h.1.2.2

theorem over {B E} (h : A.Ex B E) (hp : B ⊂ E) :
    ∃ F, A.MaxFace F E ∧ B ⊆ F := by
  let S := E.powerset.filter fun G => A.Ex G E ∧ B ⊆ G ∧ G ⊂ E
  have mem (G : Finset L) : G ∈ S ↔ A.Ex G E ∧ B ⊆ G ∧ G ⊂ E := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨h.1.1,h⟩⟩
  obtain ⟨F,hF,hm⟩ := S.exists_max_image Finset.card
    ⟨B,(mem B).2 ⟨h,Finset.Subset.refl _,hp⟩⟩
  obtain ⟨he,hb,hs⟩ := (mem F).1 hF
  refine ⟨F,⟨he,hs,?_⟩,hb⟩
  intro G hg hfg hge
  by_contra hn
  exact (Finset.card_lt_card (show F ⊂ G from ⟨hfg,hn⟩)).not_ge
    (hm G ((mem G).2 ⟨hg,Finset.Subset.trans hb hfg,hge⟩))

theorem zeros {E : Finset L} {u : Func L} (hu : u ∈ A.V)
    (hp : ∀ j ∈ E, 0 ≤ u j) {i : L} (hi : i ∈ E) (h0 : u i = 0) :
    A.Ex (E.filter fun j => u j = 0) E := by
  exact ⟨Finset.filter_subset _ _,⟨i,Finset.mem_filter.mpr ⟨hi,h0⟩⟩,u,hu,
    fun _ hj => (Finset.mem_filter.mp hj).2,fun j hj hn =>
      (hp j hj).lt_of_ne fun e => hn (Finset.mem_filter.mpr ⟨hj,e.symm⟩)⟩

/-- Subtract the largest multiple of a slack compatible with nonnegativity
off its zero set. A new vertex is pinned. -/
theorem reduce {F E} (h : A.MaxFace F E) (u : Func L) :
    ∃ c : ℝ, (∀ j ∈ E, j ∉ F → 0 ≤ u j - c * A.slack F E j) ∧
      ∃ j ∈ E, j ∉ F ∧ u j - c * A.slack F E j = 0 := by
  obtain ⟨i,hi,hm⟩ := (E \ F).exists_min_image (fun j => u j / A.slack F E j)
    (Finset.sdiff_nonempty.mpr h.2.1.2)
  obtain ⟨hie,hif⟩ := Finset.mem_sdiff.mp hi
  refine ⟨u i / A.slack F E i,fun j hj hn => sub_nonneg.mpr
    ((le_div_iff₀ ((A.sl h).2.2 j hj hn)).mp (hm j (Finset.mem_sdiff.mpr ⟨hj,hn⟩))),
    i,hie,hif,?_⟩
  rw [div_mul_cancel₀ _ ((A.sl h).2.2 i hie hif).ne',sub_self]

/-- Codimension one as the restriction-kernel property. -/
theorem proportional {F E} (h : A.MaxFace F E) {u : Func L}
    (hu : u ∈ A.V) (hz : ∀ j ∈ F, u j = 0) :
    ∃ c : ℝ, ∀ j ∈ E, u j = c * A.slack F E j := by
  obtain ⟨c,hp,i,hi,hn,he⟩ := A.reduce h u
  let v := u - c • A.slack F E
  have hv := A.V.sub_mem hu (A.V.smul_mem c (A.sl h).1)
  have hz' (j) (hj : j ∈ F) : v j = 0 := by simp [v,hz j hj,(A.sl h).2.1 j hj]
  have hpos (j) (hj : j ∈ E) : 0 ≤ v j :=
    if h' : j ∈ F then (hz' j h').ge else hp j hj h'
  have he' : v i = 0 := he
  have hG := A.zeros hv hpos hi he'
  refine ⟨c,?_⟩
  intro j hj
  apply sub_eq_zero.mp
  by_contra hne
  have hsub : F ⊆ E.filter (fun k => v k = 0) :=
    fun k hk => Finset.mem_filter.mpr ⟨h.1.1 hk,hz' k hk⟩
  have hs : E.filter (fun k => v k = 0) ⊂ E :=
    ⟨hG.1,fun H => hne (Finset.mem_filter.mp (H hj)).2⟩
  exact hn (h.2.2 _ hG hsub hs (Finset.mem_filter.mpr ⟨hi,he'⟩))

theorem positive_span {E : Finset L} {i : L} (hi : i ∈ E)
    (D : Submodule ℝ (Func L)) (hd : ∀ F, A.MaxFace F E → i ∈ F → A.slack F E ∈ D)
    (u : Func L) (hu : u ∈ A.V) (hp : ∀ j ∈ E, 0 ≤ u j) (hz : u i = 0) :
    ∃ w ∈ D, ∀ j ∈ E, w j = u j := by
  by_cases hall : ∀ j ∈ E, u j = 0
  · exact ⟨0,D.zero_mem,fun j hj => (hall j hj).symm⟩
  have hb := A.zeros hu hp hi hz
  have hs : E.filter (fun j => u j = 0) ⊂ E :=
    ⟨hb.1,fun H => hall fun _ hj => (Finset.mem_filter.mp (H hj)).2⟩
  obtain ⟨F,h,hsf⟩ := A.over hb hs
  obtain ⟨c,hc,k,hk,hkn,he⟩ := A.reduce h u
  let v := u - c • A.slack F E
  have hif := hsf (Finset.mem_filter.mpr ⟨hi,hz⟩)
  have hvj (j) (hj : j ∈ F) : v j = u j := by simp [v,(A.sl h).2.1 j hj]
  have hv := A.V.sub_mem hu (A.V.smul_mem c (A.sl h).1)
  have hvp (j) (hj : j ∈ E) : 0 ≤ v j := by
    by_cases hf : j ∈ F
    · rw [hvj j hf]; exact hp j hj
    exact hc j hj hf
  have hsmall : E.filter (fun j => v j ≠ 0) ⊂ E.filter (fun j => u j ≠ 0) := by
    constructor
    · intro j hj
      obtain ⟨hj,hne⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hj,fun hu0 => hne
        ((hvj j (hsf (Finset.mem_filter.mpr ⟨hj,hu0⟩))).trans hu0)⟩
    · intro H
      exact (Finset.mem_filter.mp (H (Finset.mem_filter.mpr
        ⟨hk,fun hu0 => hkn (hsf (Finset.mem_filter.mpr ⟨hk,hu0⟩))⟩))).2 he
  obtain ⟨w,hw,heq⟩ := positive_span hi D hd v hv hvp ((hvj i hif).trans hz)
  refine ⟨w + c • A.slack F E,D.add_mem hw (D.smul_mem c (hd _ h hif)),?_⟩
  intro j hj
  simp [heq j hj,v]
termination_by (E.filter fun j => u j ≠ 0).card
decreasing_by exact Finset.card_lt_card hsmall


theorem incident_span {E} (hr : A.Reached E) {i} (hi : i ∈ E)
    (D : Submodule ℝ (Func L)) (h1 : (1 : Func L) ∈ D)
    (hd : ∀ F, A.MaxFace F E → i ∈ F → A.slack F E ∈ D)
    (u : Func L) (hu : u ∈ A.V) :
    ∃ w ∈ D, ∀ j ∈ E, w j = u j := by
  obtain ⟨r,hrv,hri,hp⟩ := A.exposed i (A.inside hr hi)
  obtain ⟨w,hw,heq⟩ := A.positive_span hi D hd r hrv (by
    intro j hj
    by_cases he : j = i
    · rw [he,hri]
    exact (hp j (A.inside hr hj) he).le) hri
  let f := u - u i • (1 : Func L)
  let a (j : L) := -f j / r j
  obtain ⟨b,hb,hh⟩ := E.exists_max_image a ⟨i,hi⟩
  have hf := A.V.sub_mem hu (A.V.smul_mem (u i) A.unit)
  have hm := A.V.add_mem hf (A.V.smul_mem (a b) hrv)
  have hn (j) (hj : j ∈ E) : 0 ≤ f j + a b * r j := by
    by_cases hij : j = i
    · simp [hij,f,hri]
    have := (div_le_iff₀ (hp j (A.inside hr hj) hij)).mp (hh j hj)
    linarith
  obtain ⟨q,hq,hqe⟩ := A.positive_span hi D hd _ hm hn (by simp [hri])
  refine ⟨q - a b • w + u i • (1 : Func L),
    D.add_mem (D.sub_mem hq (D.smul_mem _ hw)) (D.smul_mem _ h1),?_⟩
  intro j hj
  simp [hqe j hj,heq j hj]

def model : Model L where
  V := A.V
  one := A.unit
  face := A.Reached
  facet F E := A.Reached E ∧ A.MaxFace F E
  sub h := h.2.2.1
  down h he := .step he h.2
  slack := A.slack
  mem h := (A.sl h.2).1
  vanish h := (A.sl h.2).2.1
  positive h := (A.sl h.2).2.2
  span he _ hi D h1 hd := A.incident_span he hi D h1 (fun F h => hd F ⟨he,h⟩)

/-- Binary interpolation across a facet. Shift a range-preserving extension
until it first touches zero outside the facet. The endpoint is extreme. -/
theorem lift_binary (hc : A.model.Cover) {F E} (hr : A.Reached E)
    (h : A.MaxFace F E) {u : Func L} (hu : u ∈ A.V)
    (hb : ∀ i ∈ F, u i = 0 ∨ u i = 1) :
    ∃ t : ℝ, ∀ i ∈ E, u i + t * A.slack F E i = 0 ∨ u i + t * A.slack F E i = 1 := by
  have hu' : Effect F u := by
    intro i hi
    rcases hb i hi with hi' | hi' <;> simp [hi']
  obtain ⟨s,hs⟩ := A.model.extend_of_cover hc (show A.model.facet F E from ⟨hr,h⟩) u hu hu'
  obtain ⟨c,hn,k,hk,hkn,he⟩ := A.reduce h u
  let v := u - c • A.slack F E
  have hv := A.V.sub_mem hu (A.V.smul_mem c (A.sl h).1)
  have hz : v k = 0 := he
  have hvk : 0 ≤ u k + s * A.slack F E k := (hs k hk).1
  have hcs : 0 ≤ s+c := by
    by_contra! hlt
    linarith [mul_neg_of_neg_of_pos hlt ((A.sl h).2.2 k hk hkn)]
  have vf (j) (hj : j ∈ F) : v j = u j := by simp [v,(A.sl h).2.1 j hj]
  have eff : Effect E v := by
    intro j hj
    by_cases hj' : j ∈ F
    · rw [vf j hj']; exact hu' j hj'
    refine ⟨hn j hj hj',?_⟩
    have hup : u j + s * A.slack F E j ≤ 1 := (hs j hj).2
    change u j - c * A.slack F E j ≤ 1
    linarith [mul_nonneg hcs ((A.sl h).2.2 j hj hj').le]
  have hx : A.model.Extreme E v := by
    intro g hg w hw eg ew heq
    have pin (j) (hj : j ∈ E) (hp : v j = 0 ∨ v j = 1) : g j = v j := by
      rcases hp with hp|hp <;> linarith [(eg j hj).1,(eg j hj).2,
        (ew j hj).1,(ew j hj).2,heq j hj]
    obtain ⟨t,ht⟩ := A.proportional h (A.V.sub_mem hg hv) (by
      intro j hj
      exact sub_eq_zero.mpr (pin j (h.1.1 hj) (by rw [vf j hj]; exact hb j hj)))
    have tk : g k - v k = t * A.slack F E k := ht k hk
    have ht0 := (mul_eq_zero.mp (show t * A.slack F E k = 0 from
      tk.symm.trans (sub_eq_zero.mpr (pin k hk (.inl hz))))).resolve_right
        ((A.sl h).2.2 k hk hkn).ne'
    intro j hj
    exact sub_eq_zero.mp ((ht j hj).trans (by rw [ht0,zero_mul]))
  refine ⟨-c,fun j hj => ?_⟩
  simpa [v,sub_eq_add_neg] using A.model.binary_of_cover hc hr v hv eff hx j hj

#print axioms incident_span
#print axioms proportional
#print axioms lift_binary
end Cloud
end Winter
