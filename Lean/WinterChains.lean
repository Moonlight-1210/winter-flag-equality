import WinterFrame
import WinterDouble

/-!
A flag is counted by recording its first downward step to a maximal
nonempty exposed subset, then a flag there. Use cardinality only as a
termination measure. The calibration specifies a common normalization
of the primal contents and dual quotient measures at each step.
-/
noncomputable section
open scoped Classical
open AffineExtension MeasureTheory
namespace Winter.Cloud
variable {L : Type*} (A : Cloud L)

def flags (S : Finset L) : ℕ :=
  if S.card ≤ 1 then 1 else ∑ F ∈ (A.facets S).attach, flags F.val
termination_by S.card
decreasing_by exact Finset.card_lt_card (mem_facets.mp F.property).2.1

theorem flag_rec {S : Finset L} (hs : 1 < S.card) :
    (A.flags S : ℝ) = ∑ F ∈ A.facets S, (A.flags F : ℝ) := by
  rw [flags,if_neg hs.not_ge,Finset.sum_attach (A.facets S) A.flags,Nat.cast_sum]

/-- The volume data required for passing from one affine value space to
its children. No local bound, equality test or lift is a field. -/
structure Calibration (W : Finset L → ℝ) (S : Finset L) where
  μ : Measure (A.Space S)
  haar : μ.IsAddHaarMeasure
  r₀ : A.Space S →ₗ[ℝ] ℝ
  coord₀ : r₀ (A.unitVec S) = 1
  r : Finset L → A.Space S →ₗ[ℝ] ℝ
  coord : ∀ F ∈ A.facets S, r F (A.axis S F) = 1
  c : Finset L → ℝ
  b : ℝ
  pos : ∀ F ∈ A.facets S, 0 < c F
  balance : ∀ i ∈ S, ∑ F ∈ A.facets S, c F * A.slack F S i = b
  parent : W S = b * μ.real (Shadow.cylinder (A.unitVec S) r₀ (Shadow.body S (A.valAt S)))
  child : ∀ F ∈ A.facets S, W F = c F * μ.real (Shadow.window F (A.valAt S) (r F))

structure Calibrated (W : Finset L → ℝ) : Prop where
  point : ∀ S, A.Reached S → S.card ≤ 1 → W S = 1
  step : ∀ S, A.Reached S → 1 < S.card → Nonempty (A.Calibration W S)

namespace Calibrated
variable {A} {W : Finset L → ℝ} (H : A.Calibrated W)
include H

theorem local_step {S : Finset L} (hr : A.Reached S) (hs : 1 < S.card) :
    W S ≤ ∑ F ∈ A.facets S, W F ∧
    (W S = ∑ F ∈ A.facets S, W F ↔ ∀ F ∈ A.facets S, A.CanLift F S) := by
  obtain ⟨C⟩ := H.step S hr hs
  let _ := C.haar
  have hv := volume_step hr (Finset.card_pos.mp (lt_trans Nat.zero_lt_one hs))
    C.μ C.r₀ C.coord₀ C.r C.coord C.c C.b C.pos C.balance
  rw [C.parent,Finset.sum_congr rfl C.child]
  exact hv

theorem bound {S : Finset L} (hr : A.Reached S) : W S ≤ A.flags S := by
  by_cases hs : S.card ≤ 1
  · rw [H.point S hr hs,flags,if_pos hs,Nat.cast_one]
  have hp := lt_of_not_ge hs
  rw [A.flag_rec hp]
  exact (H.local_step hr hp).1.trans (Finset.sum_le_sum fun F hf =>
    bound (.step hr (mem_facets.mp hf)))
termination_by S.card
decreasing_by exact Finset.card_lt_card (mem_facets.mp hf).2.1

theorem hereditary {S : Finset L} (hr : A.Reached S) (hs : 1 < S.card) :
    W S = A.flags S ↔ (∀ F ∈ A.facets S, A.CanLift F S) ∧
      ∀ F ∈ A.facets S, W F = A.flags F := by
  have hle (F) (hf : F ∈ A.facets S) := H.bound (.step hr (mem_facets.mp hf))
  obtain ⟨h,hiff⟩ := H.local_step hr hs
  rw [A.flag_rec hs,← Finset.sum_eq_sum_iff_of_le hle,← hiff]
  constructor
  · intro h1
    have := Finset.sum_le_sum hle
    constructor <;> linarith
  exact fun h => h.1.trans h.2

theorem equality_on_faces (h : W A.P = A.flags A.P) {S : Finset L}
    (hr : A.Reached S) : W S = A.flags S := by
  induction hr with
  | root => exact h
  | step hR hf ih =>
    have ht := lt_of_le_of_lt (Finset.card_pos.mpr hf.1.2.1 : 1 ≤ _)
      (Finset.card_lt_card hf.2.1)
    exact ((H.hereditary hR ht).mp ih).2 _ (mem_facets.mpr hf)

theorem sharp_of_cover (hc : A.model.Cover) {S : Finset L}
    (hr : A.Reached S) : W S = A.flags S := by
  by_cases hs : S.card ≤ 1
  · rw [H.point S hr hs,flags,if_pos hs,Nat.cast_one]
  apply (H.hereditary hr (lt_of_not_ge hs)).mpr
  exact ⟨fun _ hf => (cover_iff A).mp hc hr (mem_facets.mp hf),
    fun _ hf => sharp_of_cover hc (.step hr (mem_facets.mp hf))⟩
termination_by S.card
decreasing_by exact Finset.card_lt_card (mem_facets.mp hf).2.1

theorem equality_iff : W A.P = A.flags A.P ↔ A.model.Cover := by
  constructor
  · intro he
    apply (cover_iff A).mpr
    intro S F hr hf
    have ht := lt_of_le_of_lt (Finset.card_pos.mpr hf.1.2.1 : 1 ≤ _)
      (Finset.card_lt_card hf.2.1)
    exact ((H.hereditary hr ht).mp (H.equality_on_faces he hr)).1 F (mem_facets.mpr hf)
  exact fun hc => H.sharp_of_cover hc .root

theorem binary (he : W A.P = A.flags A.P) {S : Finset L} (hr : A.Reached S)
    {u : Func L} (hu : u ∈ A.V) (hb : Effect S u) (hx : A.model.Extreme S u) :
    ∀ i ∈ S, u i = 0 ∨ u i = 1 :=
  A.model.binary_of_cover (H.equality_iff.mp he) hr u hu hb hx

theorem join_normal (he : W A.P = A.flags A.P) {S F : Finset L} (hr : A.Reached S)
    (hf : A.MaxFace F S) {I J : Type*} [Fintype I] (B : A.Blocks F S I J)
    {i j : I} (hij : i ≠ j) (hv : (B.data (H.equality_iff.mp he) hr hf).Vary) :
    (B.data (H.equality_iff.mp he) hr hf).Normal :=
  B.normal (H.equality_iff.mp he) hr hf hij hv

#print axioms local_step
#print axioms bound
#print axioms hereditary
#print axioms equality_iff
#print axioms binary
#print axioms join_normal
end Calibrated
end Winter.Cloud
