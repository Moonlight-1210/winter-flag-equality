import WinterHannerFace

/-!
Convex decomposition of effects and a binary test for extendibility.

We work in the full space of functions on the labels, even when the face
does not span the configuration. Extremality is measured on the face.
Each splitting step keeps the ambient function as an exact convex
combination and increases the number of pinned labels at both endpoints.
-/
noncomputable section
open scoped Classical
open AffineExtension Set

namespace AffineExtension.Model

variable {L : Type*} {M : Model L} {F : Finset L} {u : Func L}

theorem extreme_of_fixed (hu : u ∈ M.V) (hf : M.Fixed F u) : M.Extreme F u := by
  intro g hg v _ he he' hsum i hi
  have hd : ∀ j, Pin F u j → (g - u) j = 0 := by
    rintro j ⟨hj, h⟩
    change g j - u j = 0
    rcases h with h | h <;> linarith [hsum j hj, (he j hj).1, (he j hj).2,
      (he' j hj).1, (he' j hj).2]
  exact sub_eq_zero.mp (hf _ (M.V.sub_mem hg hu) hd i hi)

private def loose (F : Finset L) (u : Func L) : Finset L :=
  F.filter fun i => ¬ Pin F u i

private theorem endpoint (he : Effect F u) {d : Func L}
    (hd : ∀ i, Pin F u i → d i = 0) (hn : ∃ i ∈ F, d i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ Effect F (u + t • d) ∧ loose F (u + t • d) ⊂ loose F u := by
  let T := F.filter fun i => d i ≠ 0
  let r (i : L) := if 0 < d i then (1 - u i) / d i else u i / -d i
  have hr (i : L) (hi : i ∈ T) : 0 < r i := by
    obtain ⟨h, hn⟩ := Finset.mem_filter.mp hi
    have hlo := (he i h).1.lt_of_ne (fun e => hn (hd i ⟨h,Or.inl e.symm⟩))
    have hup := (he i h).2.lt_of_ne (fun e => hn (hd i ⟨h,Or.inr e⟩))
    unfold r
    split
    · exact div_pos (sub_pos.mpr hup) (by assumption)
    · exact div_pos hlo (neg_pos.mpr (by grind))
  obtain ⟨i,hi,hmin⟩ := T.exists_min_image r (Finset.filter_nonempty_iff.mpr hn)
  have hp := hr i hi
  refine ⟨r i,hp,?_,?_,?_⟩
  · intro j hj
    change 0 ≤ u j + r i * d j ∧ u j + r i * d j ≤ 1
    by_cases hz : d j = 0
    · simpa [hz] using he j hj
    have hle := hmin j (Finset.mem_filter.mpr ⟨hj,hz⟩)
    rcases lt_or_gt_of_ne hz with h | h
    · rw [show r j = u j / -d j from if_neg (not_lt.mpr h.le)] at hle
      have hb := (le_div_iff₀ (neg_pos.mpr h)).mp hle
      constructor <;> linarith [(he j hj).2, mul_neg_of_pos_of_neg hp h]
    rw [show r j = (1-u j) / d j from if_pos h] at hle
    have hb := (le_div_iff₀ h).mp hle
    constructor <;> linarith [(he j hj).1, mul_pos hp h]
  · intro j hj
    obtain ⟨h, hn⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨h,fun hj' => hn ⟨h,?_⟩⟩
    simpa [hd j hj'] using hj'.2
  · intro h
    obtain ⟨hi',hn'⟩ := Finset.mem_filter.mp hi
    have hj := h (Finset.mem_filter.mpr ⟨hi',fun p => hn' (hd i p)⟩)
    refine (Finset.mem_filter.mp hj).2 ⟨hi',?_⟩
    change u i + r i * d i = 0 ∨ u i + r i * d i = 1
    unfold r
    split
    · right
      rw [div_mul_cancel₀ _ hn']
      ring
    left
    rw [div_neg,neg_mul,div_mul_cancel₀ _ hn']
    ring

/-- The decomposition holds before quotienting out functions vanishing on F. -/
theorem effect_mem_convexHull_extreme (M : Model L) {u : Func L} (hu : u ∈ M.V) (he : Effect F u) :
    u ∈ convexHull ℝ {v | v ∈ M.V ∧ Effect F v ∧ M.Extreme F v} := by
  by_cases hx : M.Fixed F u
  · exact subset_convexHull ℝ _ ⟨hu,he,extreme_of_fixed hu hx⟩
  unfold Fixed at hx
  push Not at hx
  obtain ⟨d,hd,hp,i,hi,hne⟩ := hx
  obtain ⟨t,ht,hp',hpt⟩ := endpoint he hp ⟨i,hi,hne⟩
  obtain ⟨s,hs,hm',hms⟩ := endpoint (d := -d) he
    (fun j hj => by simp [hp j hj]) ⟨i,hi,by simpa using hne⟩
  have pos := add_pos hs ht
  have ha := M.effect_mem_convexHull_extreme (M.V.add_mem hu (M.V.smul_mem t hd)) hp'
  have hb := M.effect_mem_convexHull_extreme (M.V.add_mem hu
    (M.V.smul_mem s (M.V.neg_mem hd))) hm'
  have hc := convex_convexHull ℝ _ ha hb (div_pos hs pos).le (div_pos ht pos).le
    (by rw [← add_div,div_self pos.ne'])
  convert hc using 1
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  field_simp
  ring
termination_by (loose F u).card
decreasing_by all_goals apply Finset.card_lt_card; assumption

theorem effect_mem_convexHull_binary (hc : M.Cover) (hf : M.face F)
    (hu : u ∈ M.V) (he : Effect F u) :
    u ∈ convexHull ℝ {v | v ∈ M.V ∧ ∀ z ∈ F, v z = 0 ∨ v z = 1} := by
  refine convexHull_mono ?_ (M.effect_mem_convexHull_extreme hu he)
  exact fun v hv => ⟨hv.1,M.binary_of_cover hc hf v hv.1 hv.2.1 hv.2.2⟩

end AffineExtension.Model

namespace Winter.Cloud

variable {L : Type*} {A : Cloud L} {F Q : Finset L}

/-- Restrict the model to the interval of nonempty faces under F. -/
def below (hr : A.Reached F) : Model L where
  V := A.V
  one := A.unit
  face T := A.Ex T F
  facet G T := A.Ex T F ∧ A.MaxFace G T
  sub h := h.2.2.1
  down h he := h.2.1.trans he
  slack := A.slack
  mem h := (A.sl h.2).1
  vanish h := (A.sl h.2).2.1
  positive h := (A.sl h.2).2.2
  span he _ hi D h1 hd := A.incident_span (reached_of_ex hr he) hi D h1
    (fun G h => hd G ⟨he,h⟩)

theorem canLift_of_extreme (hF : A.MaxFace F Q)
    (hl : ∀ u ∈ A.V, Effect F u → A.model.Extreme F u →
      ∃ v ∈ A.V, Effect Q v ∧ ∀ z ∈ F, v z = u z) :
    A.CanLift F Q := by
  let K : Set (Func L) := {u | ∃ t : ℝ, Effect Q (u + t • A.slack F Q)}
  have hc : Convex ℝ K := by
    rintro x ⟨s,hs⟩ y ⟨t,ht⟩ a b ha hb hab
    refine ⟨a*s+b*t,?_⟩
    intro i hi
    have h := hs i hi
    have k := ht i hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h k ⊢
    constructor
    · linarith [mul_nonneg ha h.1, mul_nonneg hb k.1]
    linarith [mul_le_mul_of_nonneg_left h.2 ha, mul_le_mul_of_nonneg_left k.2 hb]
  intro u hu he
  refine convexHull_min ?_ hc (A.model.effect_mem_convexHull_extreme hu he)
  rintro g ⟨hg,hge,hgx⟩
  obtain ⟨v,hv,hve,hvg⟩ := hl _ hg hge hgx
  obtain ⟨t,ht⟩ := A.proportional hF (A.V.sub_mem hv hg)
    (fun z hz => sub_eq_zero.mpr (hvg z hz))
  refine ⟨t,fun z hz => ?_⟩
  have hd : v z - g z = t * A.slack F Q z := ht z hz
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hd, add_sub_cancel] using hve z hz

theorem canLift_of_binary (hF : A.MaxFace F Q) (hr : A.Reached Q)
    (hc : ∀ {G T}, A.Ex T F → A.MaxFace G T →
      ∀ u ∈ A.V, ∀ i ∈ T, ∀ j ∈ T, ∃ k ∈ G, u k ≤ u i ∨ u j ≤ u k)
    (hl : ∀ u ∈ A.V, (∀ z ∈ F, u z = 0 ∨ u z = 1) →
      ∃ v ∈ A.V, Effect Q v ∧ ∀ z ∈ F, v z = u z) :
    A.CanLift F Q := by
  let M := below (.step hr hF)
  have hcov : M.Cover := fun h => hc h.1 h.2
  have hf : M.face F := ⟨Finset.Subset.refl _,hF.1.2.1,0,A.V.zero_mem,
    fun _ _ => rfl,fun _ hi hni => (hni hi).elim⟩
  exact canLift_of_extreme hF (fun u hu he hx => hl u hu (M.binary_of_cover hcov hf u hu he hx))

end Winter.Cloud

namespace Winter.HannerFace
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

theorem effect_mem_convexHull_binary {S : Finset D}
    (h : HannerFace (convexHull ℝ (S : Set D))) {u : Func D}
    (hu : u ∈ affineSpace D) (he : Effect (vertices S) u) :
    u ∈ convexHull ℝ {v | v ∈ affineSpace D ∧ ∀ z ∈ vertices S, v z = 0 ∨ v z = 1} :=
  AffineExtension.Model.effect_mem_convexHull_binary
    ((cover_iff_extendsEffects S).mpr h.extendsEffects) Cloud.Reached.root hu he

end Winter.HannerFace

#print axioms AffineExtension.Model.effect_mem_convexHull_extreme
#print axioms AffineExtension.Model.effect_mem_convexHull_binary
#print axioms Winter.Cloud.canLift_of_extreme
#print axioms Winter.Cloud.canLift_of_binary
#print axioms Winter.HannerFace.effect_mem_convexHull_binary
