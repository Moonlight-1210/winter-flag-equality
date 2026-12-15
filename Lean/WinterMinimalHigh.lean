import WinterHighCost
import WinterFirstCenter

/-! A nonsharp two-level hull with sharp proper faces and center
parameter above three has no good facet. -/
noncomputable section
open scoped Classical
open AffineExtension Set
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F : Finset L}

theorem CanLift.bound (hc : A.CanLift F S) (hf : A.MaxFace F S) :
    A.LiftBound S F 1 := by
  intro u hu he
  let v := (1/2:ℝ) • (u+1)
  have hv := A.V.smul_mem (1/2:ℝ) (A.V.add_mem hu A.unit)
  obtain ⟨a,ha⟩ := hc v hv (by
    intro i hi
    simp only [v,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.one_apply]
    constructor <;> linarith [abs_le.mp (he i hi)])
  refine ⟨(2:ℝ) • (v + a • A.slack F S) - (1:Func L),
    A.V.sub_mem (A.V.smul_mem _ (A.V.add_mem hv (A.V.smul_mem _ (A.sl hf).1))) A.unit,?_,?_⟩
  · intro i hi
    simp [v,(A.sl hf).2.1 i hi]
  intro i hi
  change |2 * (v + a • A.slack F S) i - 1| ≤ 1
  rw [abs_le]
  constructor <;> linarith [ha i hi]

theorem Blocked.not_one (h : A.Blocked S F) (ht : A.TwoLevel S) (hs : S ⊆ A.P) :
    ¬ A.LiftBound S F 1 := by
  rintro hl
  obtain ⟨hf,x,hx,y,hy,r,s,hr,hq,he⟩ := h
  have hu := A.V.sub_mem (A.V.smul_mem (2:ℝ) (A.V.add_mem hr.1.1 hq.1.1)) A.unit
  obtain ⟨v,hv,ev,hb⟩ := hl _ hu (by
    intro i hi
    have hi' := hs (hf.1.1 hi)
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.one_apply,abs_le]
    constructor <;> linarith [(hr.1.effect i hi').1,(hq.1.effect i hi').1,he i hi])
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  have e := ht.equal_diff hf hx hxf hy hyf hv hu ev
  norm_num [hr.2,hq.2] at e
  linarith [abs_le.mp (hb x hx),abs_le.mp (hb y hy)]

end Winter.Cloud

namespace Winter
open Cloud
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P S F : Finset E} {c : StrongDual ℝ ((polytope P).Space S)} {r : ℝ}

theorem HannerFace.unit_cost (h : HannerFace (convexHull ℝ (S : Set E)))
    (hs : S ⊆ vertices P) (hf : (polytope P).MaxFace F S) :
    (polytope P).LiftBound S F 1 := by
  have he : (polytope S).model.Cover := (cover_iff_extendsEffects S).mpr h.extendsEffects
  have hr : (polytope S).Reached S := by
    have h' : (polytope S).Reached (vertices S) := .root
    rwa [true_subset (P := P) hs] at h'
  exact ((Cloud.cover_iff _).mp he hr hf).bound hf

theorem Cloud.FirstLoss.not_hanner (h : (polytope P).FirstLoss S F)
    (ht : (polytope P).TwoLevel (vertices P)) : ¬ HannerFace (convexHull ℝ (S : Set E)) :=
  fun hh => h.pair.not_one (ht.face h.face) h.face.1 (hh.unit_cost h.face.1 h.pair.1)

theorem first_of_minimal (hs : S ⊆ vertices P) (hn : S.Nonempty)
    (ht : (polytope P).TwoLevel S) (hh : ¬ HannerFace (convexHull ℝ (S : Set E)))
    (hp : ∀ T, (polytope P).Ex T S → T ⊂ S → HannerFace (convexHull ℝ (T : Set E))) :
    ∃ F, (polytope S).FirstLoss S F := by
  have e := true_subset (P := P) hs
  have hs' : (polytope S).TwoLevel (vertices S) := by rw [e]; exact ht
  have hb : (polytope S).Forbidden := by
    by_contra he
    exact hh ((hannerFace_iff_rows hn).mpr ⟨hs',he⟩)
  obtain ⟨T,F,h⟩ := hb.first
  have hf : (polytope S).Ex T (vertices S) := h.face
  rw [e] at hf
  have eq : T = S := Finset.Subset.antisymm hf.1 (by
    by_contra hh'
    exact h.not_hanner hs' (hp T hf ⟨hf.1,hh'⟩))
  exact ⟨F,eq ▸ h⟩

theorem sharp_of_one_good_facet (hs : S ⊆ vertices P)
    (ht : (polytope P).TwoLevel S) (hc : (polytope P).CommonSlackCenter S c r)
    (ha : 3 < r)
    (hp : ∀ T, (polytope P).Ex T S → T ⊂ S → HannerFace (convexHull ℝ (T : Set E)))
    (hf : (polytope P).MaxFace F S) (hl : (polytope P).LiftBound S F 1) :
    HannerFace (convexHull ℝ (S : Set E)) := by
  by_contra hh
  obtain ⟨G,h⟩ := first_of_minimal hs (hf.1.2.1.mono hf.1.1) ht hh hp
  have ht' : (polytope S).TwoLevel (vertices S) := by
    rw [true_subset (P := P) hs]
    exact ht
  have hc' : (polytope S).CommonSlackCenter S c r := ⟨hc.one,hc.positive,hc.normalized⟩
  have hl' : ¬ (polytope S).LiftBound S G 2 := fun he => by
    have := ((h.center_cost ht' hc').2 2).1.mp he
    linarith
  obtain ⟨k,hk,_,_,hu⟩ := h.high_cost ht' hl'
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have := ((hu F hf).2 1).1.mp hl
  linarith

#print axioms HannerFace.unit_cost
#print axioms first_of_minimal
#print axioms sharp_of_one_good_facet
end Winter
