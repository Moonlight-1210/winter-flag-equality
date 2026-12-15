import WinterCloud
import WinterRecursion

/-! The concrete finite-dimensional space of affine vertex values.
We prove compactness and the scalar restriction interpretation for each
facet directly from maximal exposure, including lower-dimensional faces. -/
noncomputable section
open scoped Classical
open AffineExtension MeasureTheory Set
namespace Winter.Cloud
variable {L : Type*} (A : Cloud L) (S : Finset L)

def restriction : A.V →ₗ[ℝ] (S → ℝ) where
  toFun u i := u.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Space := LinearMap.range (A.restriction S)

def rep (u : Func L) (hu : u ∈ A.V) : A.Space S :=
  ⟨A.restriction S ⟨u,hu⟩,⟨⟨u,hu⟩,rfl⟩⟩

def valAt (i : L) : A.Space S →ₗ[ℝ] ℝ :=
  if h : i ∈ S then (LinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) ⟨i,h⟩).comp
    (A.Space S).subtype else 0

def unitVec : A.Space S := A.rep S 1 A.unit

variable {A S} {F : Finset L}

theorem at_mem {i : L} (hi : i ∈ S) (v : A.Space S) :
    A.valAt S i v = v.val ⟨i,hi⟩ := by
  rw [valAt,dif_pos hi]
  rfl

theorem at_rep {i : L} (hi : i ∈ S) {u : Func L} (hu : u ∈ A.V) :
    A.valAt S i (A.rep S u hu) = u i := by rw [at_mem hi]; rfl

theorem at_unit (A : Cloud L) {i : L} (hi : i ∈ S) :
    A.valAt S i (A.unitVec S) = 1 := at_rep hi A.unit

theorem has_rep (v : A.Space S) : ∃ u, ∃ hu : u ∈ A.V, A.rep S u hu = v := by
  obtain ⟨u,hu⟩ := v.property
  exact ⟨_,u.property,Subtype.ext hu⟩

theorem separates (hr : A.Reached S) (i : L) (hi : i ∈ S)
    (j : L) (hj : j ∈ S) (hn : i ≠ j) : A.valAt S i ≠ A.valAt S j := by
  obtain ⟨f,hf,h0,hp⟩ := A.exposed i (A.inside hr hi)
  intro he
  have ht := LinearMap.congr_fun he (A.rep S f hf)
  rw [at_rep hi,at_rep hj,h0] at ht
  exact (hp j (A.inside hr hj) hn.symm).ne ht

theorem body_rep {u : Func L} (hu : u ∈ A.V) (hf : F ⊆ S) :
    A.rep S u hu ∈ Shadow.body F (A.valAt S) ↔ Effect F u := by
  constructor
  · intro h i hi
    simpa [at_rep (hf hi)] using h i hi
  intro h i hi
  rw [at_rep (hf hi)]
  exact h i hi

theorem compact_body (A : Cloud L) (S : Finset L) :
    IsCompact (Shadow.body S (A.valAt S)) := by
  let K : Set (S → ℝ) := {w | ∀ i, w i ∈ Icc (0:ℝ) 1}
  have hk : IsCompact K := isCompact_pi_infinite fun _ => isCompact_Icc
  have he : Shadow.body S (A.valAt S) = (A.Space S).subtype ⁻¹' K := by
    ext u
    constructor
    · intro h i
      simpa [at_mem i.property] using h i i.property
    intro h i hi
    rw [at_mem hi]
    exact h ⟨i,hi⟩
  rw [he]
  exact (LinearMap.isClosedEmbedding_of_injective (Submodule.ker_subtype _)).isCompact_preimage hk

def direction (h : A.MaxFace F S) : A.Space S := A.rep S (A.slack F S) (A.sl h).1

theorem kernel_line (h : A.MaxFace F S) {u : A.Space S}
    (hz : ∀ i ∈ F, A.valAt S i u = 0) : ∃ c : ℝ, u = c • direction h := by
  obtain ⟨v,hv,rfl⟩ := has_rep u
  obtain ⟨c,hc⟩ := A.proportional h hv (fun i hi => by
    simpa [at_rep (h.1.1 hi)] using hz i hi)
  refine ⟨c,Subtype.ext ?_⟩
  funext i
  exact hc i i.property

theorem compact_window (h : A.MaxFace F S) {r : A.Space S →ₗ[ℝ] ℝ}
    (hr : r (direction h) = 1) : IsCompact (Shadow.window F (A.valAt S) r) := by
  let ev : Option F → A.Space S →ₗ[ℝ] ℝ
    | none => r
    | some i => A.valAt S i
  let D := LinearMap.pi ev
  have hi : LinearMap.ker D = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    have h0 : ∀ i, ev i u = 0 := congrFun (LinearMap.mem_ker.mp hu)
    obtain ⟨c,hc⟩ := kernel_line h (u := u) (fun i hi => h0 (some ⟨i,hi⟩))
    have h1 : r u = 0 := h0 none
    rw [hc,map_smul,hr,smul_eq_mul,mul_one] at h1
    rw [hc,h1,zero_smul]
    exact Submodule.zero_mem _
  let K : Set (Option F → ℝ) := {w | ∀ i, w i ∈ Icc (0:ℝ) 1}
  have hk : IsCompact K := isCompact_pi_infinite fun _ => isCompact_Icc
  have he : Shadow.window F (A.valAt S) r = D ⁻¹' K := by
    ext u
    constructor
    · intro h i
      cases i with
      | none => exact h.1
      | some i => exact h.2 _ i.property
    intro h
    exact ⟨h none,fun i hi => h (some ⟨i,hi⟩)⟩
  rw [he]
  exact (LinearMap.isClosedEmbedding_of_injective hi).isCompact_preimage hk


def CanLift (A : Cloud L) (F S : Finset L) : Prop :=
  ∀ u ∈ A.V, Effect F u → ∃ t : ℝ, Effect S (u + t • A.slack F S)

theorem lift_iff (h : A.MaxFace F S) :
    Shadow.Extend S F (A.valAt S) (direction h) ↔ A.CanLift F S := by
  have iff (u : Func L) (hu : u ∈ A.V) (t : ℝ) :
      A.rep S u hu + t • direction h ∈ Shadow.body S (A.valAt S) ↔
      Effect S (u + t • A.slack F S) := by
    exact body_rep (A.V.add_mem hu (A.V.smul_mem _ (A.sl h).1)) (Finset.Subset.refl S)
  constructor
  · intro he u hu hf
    obtain ⟨t,ht⟩ := he _ ((body_rep hu h.1.1).mpr hf)
    exact ⟨t,(iff u hu t).mp ht⟩
  intro he v hv
  obtain ⟨u,hu,rfl⟩ := has_rep v
  obtain ⟨t,ht⟩ := he _ hu ((body_rep hu h.1.1).mp hv)
  exact ⟨t,(iff u hu t).mpr ht⟩

theorem cover_of_lift (h : A.MaxFace F S) (hl : A.CanLift F S)
    (u : Func L) (hu : u ∈ A.V) (i : L) (hi : i ∈ S) (j : L) (hj : j ∈ S) :
    ∃ k ∈ F, u k ≤ u i ∨ u j ≤ u k := by
  by_contra! hn
  obtain ⟨a,ha,hmin⟩ := F.exists_min_image u h.1.2.1
  obtain ⟨b,hb,hmax⟩ := F.exists_max_image u h.1.2.1
  let l := (u i + u a)/2
  let m := (u b + u j)/2
  have hl' : u i < l := by unfold l; linarith [(hn a ha).1]
  have hm' : m < u j := by unfold m; linarith [(hn b hb).2]
  have hlm : l < m := by unfold l m; linarith [hmax a ha,(hn a ha).1,(hn b hb).2]
  let g := (m-l)⁻¹ • (u - l • (1 : Func L))
  have hg := A.V.smul_mem (m-l)⁻¹ (A.V.sub_mem hu (A.V.smul_mem l A.unit))
  have val (k) : g k = (m-l)⁻¹ * (u k-l) := by simp [g]
  have hp := sub_pos.mpr hlm
  have he : Effect F g := by
    intro k hk
    rw [val]
    refine ⟨mul_nonneg (inv_pos.mpr hp).le ?_,(inv_mul_le_iff₀ hp).mpr ?_⟩
    · unfold l; linarith [hmin k hk,(hn a ha).1]
    · linarith [show u b < m by unfold m; linarith [(hn b hb).2],hmax k hk]
  obtain ⟨t,ht⟩ := hl g hg he
  have nonneg (k) (hk : k ∈ S) : 0 ≤ A.slack F S k := by
    by_cases hfk : k ∈ F
    · exact ((A.sl h).2.1 k hfk).ge
    exact ((A.sl h).2.2 k hk hfk).le
  have lo : 0 ≤ g i + t * A.slack F S i := (ht i hi).1
  have up : g j + t * A.slack F S j ≤ 1 := (ht j hj).2
  rw [val] at lo up
  rcases le_total t 0 with h0|h0
  · linarith [mul_nonpos_of_nonpos_of_nonneg h0 (nonneg i hi),
      mul_neg_of_pos_of_neg (inv_pos.mpr hp) (sub_neg.mpr hl')]
  have : 1 < (m-l)⁻¹ * (u j-l) := (lt_inv_mul_iff₀ hp).mpr (by linarith)
  linarith [mul_nonneg h0 (nonneg j hj)]

theorem cover_iff (A : Cloud L) :
    A.model.Cover ↔ ∀ {S F}, A.Reached S → A.MaxFace F S → A.CanLift F S := by
  constructor
  · exact fun hc _ _ hr h => A.model.extend_of_cover hc ⟨hr,h⟩
  exact fun hl _ _ h => cover_of_lift h.2 (hl h.1 h.2)

def facets (A : Cloud L) (S : Finset L) : Finset (Finset L) :=
  S.powerset.filter fun F => A.MaxFace F S

@[simp] theorem mem_facets : F ∈ A.facets S ↔ A.MaxFace F S := by
  rw [facets,Finset.mem_filter,Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1.1,h⟩⟩

def axis (A : Cloud L) (S F : Finset L) : A.Space S :=
  if h : A.MaxFace F S then direction h else 0

theorem axis_eq (h : A.MaxFace F S) : A.axis S F = direction h := by rw [axis,dif_pos h]

theorem at_axis (h : A.MaxFace F S) {i} (hi : i ∈ S) :
    A.valAt S i (A.axis S F) = A.slack F S i := by
  rw [axis_eq h]
  exact at_rep hi (A.sl h).1

theorem axis_positive (h : A.MaxFace F S) :
    (Shadow.active S (A.valAt S) (A.axis S F)).Nonempty := by
  obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr h.2.1.2
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,by rw [at_axis h hi]; exact (A.sl h).2.2 _ hi hn⟩⟩

theorem coordinates (A : Cloud L) (S : Finset L) :
    ∃ r : Finset L → A.Space S →ₗ[ℝ] ℝ,
      ∀ F ∈ A.facets S, r F (A.axis S F) = 1 := by
  have hex (F : Finset L) : ∃ r : A.Space S →ₗ[ℝ] ℝ,
      F ∈ A.facets S → r (A.axis S F) = 1 := by
    by_cases h : F ∈ A.facets S
    · obtain ⟨i,hi⟩ := axis_positive (mem_facets.mp h)
      have hp := (Finset.mem_filter.mp hi).2
      exact ⟨(A.valAt S i (A.axis S F))⁻¹ • A.valAt S i,fun _ => inv_mul_cancel₀ hp.ne'⟩
    exact ⟨0,fun H => (h H).elim⟩
  exact Classical.axiomOfChoice hex

/-- For the actual affine value space on a finite configuration, only
a positive balance and the Haar coordinate choices remain as inputs. -/
theorem volume_step (hr : A.Reached S) (hne : S.Nonempty)
    (μ : Measure (A.Space S)) [μ.IsAddHaarMeasure]
    (r₀ : A.Space S →ₗ[ℝ] ℝ) (hr₀ : r₀ (A.unitVec S) = 1)
    (r : Finset L → A.Space S →ₗ[ℝ] ℝ)
    (hrr : ∀ F ∈ A.facets S, r F (A.axis S F) = 1)
    (c : Finset L → ℝ) (b : ℝ) (hc : ∀ F ∈ A.facets S, 0 < c F)
    (hs : ∀ i ∈ S, ∑ F ∈ A.facets S, c F * A.slack F S i = b) :
    let m := b * μ.real (Shadow.cylinder (A.unitVec S) r₀ (Shadow.body S (A.valAt S)))
    let n := ∑ F ∈ A.facets S, c F * μ.real (Shadow.window F (A.valAt S) (r F))
    m ≤ n ∧ (m = n ↔ ∀ F ∈ A.facets S, A.CanLift F S) := by
  have sub (F) (hf : F ∈ A.facets S) := (mem_facets.mp hf).1.1
  have hp (F) (hf : F ∈ A.facets S) (i) (hi : i ∈ S) :
      0 ≤ A.valAt S i (A.axis S F) := by
    have h := mem_facets.mp hf
    rw [at_axis h hi]
    by_cases he : i ∈ F
    · exact ((A.sl h).2.1 _ he).ge
    exact ((A.sl h).2.2 _ hi he).le
  have hz (F) (hf : F ∈ A.facets S) (i) (hi : i ∈ F) :
      A.valAt S i (A.axis S F) = 0 :=
    (at_axis (mem_facets.mp hf) (sub F hf hi)).trans ((A.sl (mem_facets.mp hf)).2.1 _ hi)
  have hw (F) (hf : F ∈ A.facets S) := compact_window (mem_facets.mp hf)
    (r := r F) (by rw [← axis_eq (mem_facets.mp hf)]; exact hrr F hf)
  have hbal (i) (hi : i ∈ S) : ∑ F ∈ A.facets S, c F * A.valAt S i (A.axis S F) = b := by
    rw [← hs i hi]
    exact Finset.sum_congr rfl fun F hf => by rw [at_axis (mem_facets.mp hf) hi]
  have hv := Shadow.recursion μ S (A.valAt S) (A.facets S) id (A.axis S) r c b
    (fun _ hi => A.at_unit hi) (separates hr) (compact_body A S) hne hp
    (fun _ hf => axis_positive (mem_facets.mp hf)) hrr hr₀ hbal sub hz hw hc
  refine ⟨hv.1,hv.2.trans ?_⟩
  apply forall_congr'
  intro F
  apply forall_congr'
  intro hf
  rw [axis_eq (mem_facets.mp hf)]
  exact lift_iff (mem_facets.mp hf)

#print axioms cover_iff
#print axioms coordinates
#print axioms volume_step
end Winter.Cloud
