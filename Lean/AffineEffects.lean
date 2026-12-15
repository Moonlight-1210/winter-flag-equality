import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Extreme affine effects and extension on finite families of faces.
The ambient unital linear space consists of functions on the vertex labels.
An inclusion from a facet is encoded by a positive slack and the ability
to extend unit-interval functions by adjusting this slack.
-/
noncomputable section
open scoped Classical
namespace AffineExtension

variable {I : Type*}
abbrev Func (I : Type*) := I → ℝ
def Effect (E : Finset I) (f : Func I) : Prop :=
  ∀ i ∈ E, 0 ≤ f i ∧ f i ≤ 1
def Pin (E : Finset I) (f : Func I) (i : I) : Prop :=
  i ∈ E ∧ (f i = 0 ∨ f i = 1)

structure Model (I : Type*) where
  V : Submodule ℝ (Func I)
  one : (1 : Func I) ∈ V
  face : Finset I → Prop
  facet : Finset I → Finset I → Prop
  sub : ∀ {F E}, facet F E → F ⊂ E
  down : ∀ {F E}, facet F E → face E → face F
  slack : Finset I → Finset I → Func I
  mem : ∀ {F E}, facet F E → slack F E ∈ V
  vanish : ∀ {F E}, facet F E → ∀ i ∈ F, slack F E i = 0
  positive : ∀ {F E}, facet F E → ∀ i ∈ E, i ∉ F → 0 < slack F E i
  /-- In the affine hull, the incident facet normals at a vertex span the dual. -/
  span : ∀ {E}, face E → ∀ i ∈ E, ∀ D : Submodule ℝ (Func I),
    (1 : Func I) ∈ D → (∀ F, facet F E → i ∈ F → slack F E ∈ D) →
    ∀ f ∈ V, ∃ g ∈ D, ∀ j ∈ E, g j = f j

namespace Model
variable (M : Model I)

def Extend : Prop :=
  ∀ {F E}, M.facet F E → ∀ f ∈ M.V, Effect F f →
    ∃ t : ℝ, Effect E (f + t • M.slack F E)

def Extreme (E : Finset I) (f : Func I) : Prop :=
  ∀ g ∈ M.V, ∀ h ∈ M.V, Effect E g → Effect E h →
    (∀ i ∈ E, g i + h i = 2 * f i) → ∀ i ∈ E, g i = f i

def Fixed (E : Finset I) (f : Func I) : Prop :=
  ∀ u ∈ M.V, (∀ i, Pin E f i → u i = 0) → ∀ i ∈ E, u i = 0

theorem perturb {E : Finset I} {f u : Func I} (hf : Effect E f)
    (hu : ∀ i, Pin E f i → u i = 0) :
    ∃ t : ℝ, 0 < t ∧ Effect E (f + t • u) ∧ Effect E (f - t • u) := by
  induction E using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp [Effect],by simp [Effect]⟩
  | @insert j E hj ih =>
    have he : Effect E f := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨t,ht,hp,hm⟩ := ih he
      (fun i hi => hu i ⟨Finset.mem_insert_of_mem hi.1,hi.2⟩)
    have hj' := Finset.mem_insert_self j E
    obtain ⟨ha,hb⟩ := hf j hj'
    obtain ⟨s,hs,hst,h1,h2⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ t ∧
        (0 ≤ f j + s * u j ∧ f j + s * u j ≤ 1) ∧
        (0 ≤ f j - s * u j ∧ f j - s * u j ≤ 1) := by
      by_cases hz : u j = 0
      · exact ⟨t, ht, le_rfl, by simp [hz, ha, hb], by simp [hz, ha, hb]⟩
      have ha' := ha.lt_of_ne (fun e => hz (hu j ⟨hj',Or.inl e.symm⟩))
      have hb' := hb.lt_of_ne (fun e => hz (hu j ⟨hj',Or.inr e⟩))
      let s := min t (min (f j) (1 - f j) / |u j|)
      have hu' := abs_pos.mpr hz
      have hs : 0 < s := lt_min ht (div_pos (lt_min ha' (sub_pos.mpr hb')) hu')
      have hsu : s * |u j| ≤ min (f j) (1 - f j) :=
        (le_div_iff₀ hu').mp (min_le_right _ _)
      have hsu' := mul_le_mul_of_nonneg_left (le_abs_self (u j)) hs.le
      have hsu'' := mul_le_mul_of_nonneg_left (neg_le_abs (u j)) hs.le
      obtain ⟨h3,h4⟩ := le_min_iff.mp hsu
      refine ⟨s,hs,min_le_left _ _,?_,?_⟩ <;> constructor <;> linarith
    have hbound (i : I) (hi : i ∈ E) :
        (0 ≤ f i + s * u i ∧ f i + s * u i ≤ 1) ∧
        (0 ≤ f i - s * u i ∧ f i - s * u i ≤ 1) := by
      obtain ⟨a,b⟩ := hp i hi
      obtain ⟨c,d⟩ := hm i hi
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at a b c d
      rcases le_total 0 (u i) with hi' | hi'
      · have := mul_le_mul_of_nonneg_right hst hi'
        have := mul_nonneg hs.le hi'
        constructor <;> constructor <;> linarith
      · have := mul_le_mul_of_nonpos_right hst hi'
        have := mul_nonpos_of_nonneg_of_nonpos hs.le hi'
        constructor <;> constructor <;> linarith
    refine ⟨s,hs,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact h1
      · exact (hbound i hi).1
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h2
    · exact (hbound i hi).2

theorem fixed_of_extreme {E : Finset I} {f : Func I} (hf : Effect E f)
    (hm : f ∈ M.V) (hx : M.Extreme E f) : M.Fixed E f := by
  intro u hu hz
  obtain ⟨t,ht,hp,hn⟩ := perturb hf hz
  have he := hx _ (M.V.add_mem hm (M.V.smul_mem t hu))
    _ (M.V.sub_mem hm (M.V.smul_mem t hu)) hp hn
    (by intro i hi; simp only [Pi.add_apply,Pi.sub_apply]; ring)
  intro i hi
  have h : f i + t * u i = f i := he i hi
  exact (mul_eq_zero.mp (show t * u i = 0 by linarith)).resolve_left ht.ne'

theorem unique {F E : Finset I} {f : Func I} (h : M.facet F E)
    (lo : ∃ i ∈ E, i ∉ F ∧ f i = 0) (hi : ∃ j ∈ E, j ∉ F ∧ f j = 1)
    (s : ℝ) (hs : Effect E (f + s • M.slack F E)) : s = 0 := by
  obtain ⟨i,hie,hif,hiz⟩ := lo
  obtain ⟨j,hje,hjf,hjo⟩ := hi
  have a : 0 ≤ f i + s * M.slack F E i := (hs i hie).1
  have b : f j + s * M.slack F E j ≤ 1 := (hs j hje).2
  rcases lt_trichotomy s 0 with hl | hz | hr
  · linarith [mul_neg_of_neg_of_pos hl (M.positive h i hie hif)]
  · exact hz
  · linarith [mul_pos hr (M.positive h j hje hjf)]

theorem descend (he : M.Extend) {F E : Finset I} {f : Func I}
    (h : M.facet F E) (hm : f ∈ M.V) (hx : M.Extreme E f)
    (lo : ∃ i ∈ E, i ∉ F ∧ f i = 0) (hi : ∃ j ∈ E, j ∉ F ∧ f j = 1) :
    M.Extreme F f := by
  intro g hg u hu hgb hub heq

  let d := g - f
  have hd := M.V.sub_mem hg hm
  have hu' : Effect F (f - d) := by
    intro i hit
    have heqi : (f - d) i = u i := by
      change f i - (g i - f i) = u i
      linarith [heq i hit]
    rw [heqi]
    exact hub i hit
  obtain ⟨s,hs⟩ := he h _ hg hgb
  obtain ⟨t,ht⟩ := he h _ (M.V.sub_mem hm hd) hu'
  have hup (i : I) : (g + s • M.slack F E) i +
      (f - d + t • M.slack F E) i = 2 * (f + ((s+t)/2) • M.slack F E) i := by
    simp only [d,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hz := M.unique h lo hi ((s+t)/2) (by
    intro i hi'
    constructor <;> linarith [(hs i hi').1,(hs i hi').2,(ht i hi').1,(ht i hi').2,hup i])
  have hx' := hx _ (M.V.add_mem hg (M.V.smul_mem s (M.mem h))) _
    (M.V.add_mem (M.V.sub_mem hm hd) (M.V.smul_mem t (M.mem h))) hs ht
    (by intro i hi'; simpa [hz,d] using hup i)
  intro i hii
  simpa [M.vanish h i hii] using hx' i ((M.sub h).1 hii)

/-- Functions whose product with f, restricted to the pinned labels
and one specified vertex, is represented in the same linear space. -/
def multiplier (E : Finset I) (f : Func I) (v : I) : Submodule ℝ (Func I) where
  carrier := {u | ∃ g ∈ M.V, ∀ i, Pin E f i ∨ i = v → g i = f i * u i}
  zero_mem' := ⟨0,M.V.zero_mem,by simp⟩
  add_mem' := by
    rintro a b ⟨g,hg,eg⟩ ⟨u,hu,eu⟩
    refine ⟨g + u,M.V.add_mem hg hu,?_⟩
    intro i hi
    simp [eg i hi,eu i hi,mul_add]
  smul_mem' := by
    rintro a b ⟨g,hg,eg⟩
    refine ⟨a • g,M.V.smul_mem a hg,?_⟩
    intro i hi
    simp only [Pi.smul_apply,smul_eq_mul,eg i hi]
    ring

theorem binary (he : M.Extend) {E : Finset I} (hh : M.face E) (f : Func I)
    (hm : f ∈ M.V) (hf : Effect E f) (hx : M.Extreme E f) :
    ∀ v ∈ E, f v = 0 ∨ f v = 1 := by
  intro v hv
  by_contra hn
  have hone : (1 : Func I) ∈ M.multiplier E f v :=
    ⟨f,hm,by intro i hi; simp⟩
  have hfac (F : Finset I) (h : M.facet F E) (hvf : v ∈ F) :
      M.slack F E ∈ M.multiplier E f v := by
    by_cases lo : ∃ i ∈ E, i ∉ F ∧ f i = 0
    · by_cases hi : ∃ j ∈ E, j ∉ F ∧ f j = 1
      · have hs := M.descend he h hm hx lo hi
        exfalso
        exact hn (binary he (M.down h hh) f hm (fun i hi' =>
          hf i ((M.sub h).1 hi')) hs v hvf)
      refine ⟨0,M.V.zero_mem,?_⟩
      intro i hi'
      by_cases hit : i ∈ F
      · simp [M.vanish h i hit]
      rcases hi' with ⟨hie,hiz | hio⟩ | rfl
      · simp [hiz]
      · exact (hi ⟨i,hie,hit,hio⟩).elim
      · exact (hit hvf).elim
    refine ⟨M.slack F E,M.mem h,?_⟩
    intro i hi'
    by_cases hit : i ∈ F
    · simp [M.vanish h i hit]
    rcases hi' with ⟨hie,hiz | hio⟩ | rfl
    · exact (lo ⟨i,hie,hit,hiz⟩).elim
    · simp [hio]
    · exact (hit hvf).elim
  obtain ⟨q,hq,hqe⟩ := M.span hh v hv _ hone hfac f hm
  obtain ⟨u,hu,huq⟩ := hq
  have hfix := M.fixed_of_extreme hf hm hx _ (M.V.sub_mem hu hm) (by
    intro i hi
    rw [Pi.sub_apply,huq i (Or.inl hi),hqe i hi.1]
    rcases hi.2 with heq | heq <;> simp [heq])
  have hzero := hfix v hv
  rw [Pi.sub_apply,huq v (Or.inr rfl),hqe v hv] at hzero
  have hz : f v * (f v - 1) = 0 := by linarith
  exact hn ((mul_eq_zero.mp hz).imp_right sub_eq_zero.mp)
termination_by E.card
decreasing_by exact Finset.card_lt_card (M.sub h)

/-- No pair of values strictly brackets the whole facet range. -/
def Cover : Prop :=
  ∀ {F E}, M.facet F E → ∀ g ∈ M.V, ∀ i ∈ E, ∀ j ∈ E,
    ∃ k ∈ F, g k ≤ g i ∨ g j ≤ g k

theorem extend_of_cover (hc : M.Cover) : M.Extend := by
  intro F E h f hm hb
  let p := M.slack F E
  let A (i : I) := (-f i) / p i
  let B (i : I) := (1-f i) / p i
  obtain ⟨i,hi,hmax⟩ := (E \ F).exists_max_image A (Finset.sdiff_nonempty.mpr (M.sub h).2)
  obtain ⟨hie,hif⟩ := Finset.mem_sdiff.mp hi
  have upper (j : I) (hje : j ∈ E) (hjf : j ∉ F) : A i ≤ B j := by
    by_contra! hlt
    obtain ⟨s,hbs,hsa⟩ := exists_between hlt
    have hlo : f i + s * p i < 0 := by
      linarith [(lt_div_iff₀ (M.positive h i hie hif)).mp hsa]
    have hhi : 1 < f j + s * p j := by
      linarith [(div_lt_iff₀ (M.positive h j hje hjf)).mp hbs]
    obtain ⟨k,hk,hk'⟩ := hc h _ (M.V.add_mem hm (M.V.smul_mem s (M.mem h))) i hie j hje
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,M.vanish h k hk,mul_zero,add_zero] at hk'
    rcases hk' with h1 | h1 <;> linarith [(hb k hk).1,(hb k hk).2]
  refine ⟨A i,?_⟩
  intro j hj
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hj' : j ∈ F
  · simpa [M.vanish h j hj'] using hb j hj'
  have lo := (div_le_iff₀ (M.positive h j hj hj')).mp
    (hmax j (Finset.mem_sdiff.mpr ⟨hj,hj'⟩))
  have hi' := (le_div_iff₀ (M.positive h j hj hj')).mp (upper j hj hj')
  constructor <;> linarith

theorem binary_of_cover (hc : M.Cover) {E : Finset I} (hh : M.face E)
    (f : Func I) (hm : f ∈ M.V) (hf : Effect E f) (hx : M.Extreme E f) :
    ∀ v ∈ E, f v = 0 ∨ f v = 1 := M.binary (M.extend_of_cover hc) hh f hm hf hx

#print axioms extend_of_cover
#print axioms binary_of_cover
#print axioms fixed_of_extreme
#print axioms descend
#print axioms binary
end Model
end AffineExtension


