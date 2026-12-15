import WinterOrderBound

/-! Equality of the optimal simultaneous linear and individual costs at
the first obstruction, with an optimal signed extension operator. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F : Finset L} {x y : L} {a : ℝ}

/-- Linear extension on the affine data subspace, allowing arbitrary faces. -/
def SectionBound (A : Cloud L) (S F : Finset L) (a : ℝ) : Prop :=
  ∃ R : A.Space F →ₗ[ℝ] Func L, (∀ u, R u ∈ A.V) ∧
    (∀ u (i : F), R u i = u.val i) ∧
    ∀ u, (∀ i, |u.val i| ≤ 1) → ∀ z ∈ S, |R u z| ≤ a

theorem SectionBound.scalar (h : A.SectionBound S F a) : A.LiftBound S F a := by
  obtain ⟨R,hr,he,hb⟩ := h
  intro v hv h
  exact ⟨R (A.rep F v hv),hr _,fun i hi => he _ ⟨i,hi⟩,hb _ (fun i => h i i.property)⟩

theorem LiftBound.pair (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F) (h : A.LiftBound S F a) :
    1 ≤ a ∧ ‖A.probe F x - A.probe F y‖ ≤ 2 * a := by
  obtain ⟨v,_,he,hb⟩ := h 1 A.unit (fun _ _ => by simp)
  obtain ⟨i,hi⟩ := hf.1.2.1
  have ha : 1 ≤ a := by simpa [he _ hi] using hb i (hf.1.1 hi)
  refine ⟨ha,ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) ?_⟩
  intro f hn
  obtain ⟨w,hw,rfl⟩ := has_rep f
  have hw1 (i) (hi : i ∈ F) : |w i| ≤ 1 := by
    rw [← Real.norm_eq_abs,← hn]
    exact norm_le_pi_norm (A.rep F w hw).val ⟨i,hi⟩
  obtain ⟨v,hv,he,hb⟩ := h w hw hw1
  obtain ⟨hx',hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy',hyf⟩ := Finset.mem_sdiff.mp hy
  rw [ht.delta hf hx hy hw,← ht.equal_diff hf hx' hxf hy' hyf hv hw he,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [abs_le.mp (hb x hx'),abs_le.mp (hb y hy')]

theorem FirstLoss.signed (h : A.FirstLoss S F) (ht : A.TwoLevel A.P)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F)
    {u : Func L} (hu : u ∈ A.V) (hb : ∀ j ∈ F, u j = 0 ∨ u j = 1)
    (hd : 1 < u x - u y) :
    ∃ R : A.Space F →ₗ[ℝ] Func L, (∀ v, R v ∈ A.V) ∧
      (∀ v (i : F), R v i = v.val i) ∧
      (∀ v, (∀ i, 0 ≤ v.val i) → ∀ z ∈ S \ F, R v z ≤ 0) ∧
      ∀ z ∈ S \ F, -‖A.probe F x - A.probe F y‖ ≤ 2 * R (A.unitVec F) z := by
  have hs := ht.face h.face
  have hf := h.pair.1
  obtain ⟨p,hp,hp0,hpg⟩ := hs.majorant hf hx hy
  obtain ⟨g,hg,h0,h1⟩ := hs hf
  let R : A.Space F →ₗ[ℝ] Func L :=
    A.V.subtype.comp (A.prolong F) -
      ((A.probe F y).toLinearMap + p.comp (A.Space F).subtype).smulRight g
  have e (v : A.Space F) (j : L) :
      R v j = (A.prolong F v).val j - ((A.prolong F v).val y + p v.val) * g j := rfl
  have et (v : A.Space F) (z) (hz : z ∈ S \ F) :
      R v z = (A.prolong F v).val z - (A.prolong F v).val y - p v.val := by
    obtain ⟨hz,hzf⟩ := Finset.mem_sdiff.mp hz
    rw [e,h1 _ hz hzf,mul_one]
    ring
  refine ⟨R,fun v => A.V.sub_mem (A.prolong F v).property
    (A.V.smul_mem ((A.prolong F v).val y + p v.val) hg),?_,?_,?_⟩
  · intro v i
    rw [e,h0 i i.property,mul_zero,sub_zero,prolong_val _ _ _ _ i.property,at_mem i.property]
  · intro v hv z hz
    rw [et _ _ hz,sub_nonpos]
    have ev (i : F) : (A.prolong F v).val i = v.val i := by
      rw [prolong_val _ _ _ _ i.property,at_mem i.property]
    have hc := h.envelope ht hx hy hz hu hb hd p hp0 hpg (A.prolong F v).property
      (fun j hj => (hv ⟨j,hj⟩).trans_eq (ev ⟨j,hj⟩).symm)
    rwa [funext ev] at hc
  intro z hz
  have hc := hs.delta hf hz hy A.unit
  change (A.prolong F (A.unitVec F)).val z - (A.prolong F (A.unitVec F)).val y =
    (1:ℝ) - 1 at hc
  rw [et _ _ hz,hc,sub_self,zero_sub]
  change -_ ≤ 2 * -(p 1)
  linarith

#print axioms SectionBound.scalar
#print axioms LiftBound.pair
#print axioms FirstLoss.signed
end Winter.Cloud

namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F : Finset L} {x y : L} {a : ℝ}

theorem FirstLoss.pair_cost (h : A.FirstLoss S F) (ht : A.TwoLevel A.P)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F)
    {u : Func L} (hu : u ∈ A.V) (hb : ∀ j ∈ F, u j = 0 ∨ u j = 1)
    (hd : 1 < u x - u y) (a : ℝ) :
    (A.LiftBound S F a ↔ 1 ≤ a ∧ ‖A.probe F x - A.probe F y‖ ≤ 2*a) ∧
    (A.SectionBound S F a ↔ 1 ≤ a ∧ ‖A.probe F x - A.probe F y‖ ≤ 2*a) := by
  have hl := LiftBound.pair (a := a) (ht.face h.face) h.pair.1 hx hy
  have he (hc : 1 ≤ a ∧ ‖A.probe F x - A.probe F y‖ ≤ 2*a) : A.SectionBound S F a := by
    obtain ⟨R,hr,he,hs,hR⟩ := h.signed ht hx hy hu hb hd
    refine ⟨R,hr,he,?_⟩
    intro v hv z hz
    by_cases hf : z ∈ F
    · rw [he v ⟨z,hf⟩]
      exact (hv _).trans hc.1
    have hm := Finset.mem_sdiff.mpr ⟨hz,hf⟩
    have hp := hs (A.unitVec F + v) (fun i => by
      change 0 ≤ (1:ℝ) + v.val i
      linarith [(abs_le.mp (hv i)).1]) z hm
    have hn := hs (A.unitVec F - v) (fun i => by
      change 0 ≤ (1:ℝ) - v.val i
      linarith [(abs_le.mp (hv i)).2]) z hm
    rw [map_add,Pi.add_apply] at hp
    rw [map_sub,Pi.sub_apply] at hn
    exact abs_le.mpr ⟨by linarith [hc.2,hR z hm],by linarith [hc.2,hR z hm]⟩
  exact ⟨⟨hl,fun ha => (he ha).scalar⟩,⟨fun h' => hl h'.scalar,he⟩⟩

/-- Every failed facet of an inclusion-minimal nonsharp two-level face
has the same cost for individual extensions and a linear right inverse. -/
theorem FirstLoss.simultaneous (h : A.FirstLoss S F) (ht : A.TwoLevel A.P) (a : ℝ) :
    A.SectionBound S F a ↔ A.LiftBound S F a := by
  obtain ⟨hf,x,hx,y,hy,p,q,hp,hq,he⟩ := h.pair
  have hs : F ⊆ A.P := hf.1.1.trans h.face.1
  have hu := A.V.add_mem hp.1.1 hq.1.1
  have hb (i) (hi : i ∈ F) : (p+q) i = 0 ∨ (p+q) i = 1 := by
    simp only [Pi.add_apply]
    rcases hp.1.binary i (hs hi) with e|e <;> rcases hq.1.binary i (hs hi) with f|f <;>
      (first | left; linarith [he i hi] | right; linarith [he i hi])
  have hd : 1 < (p+q) x - (p+q) y := by norm_num [hp.2,hq.2]
  obtain ⟨hl,hr⟩ := h.pair_cost ht hx hy hu hb hd a
  exact hr.trans hl.symm

#print axioms FirstLoss.pair_cost
#print axioms FirstLoss.simultaneous
end Winter.Cloud
