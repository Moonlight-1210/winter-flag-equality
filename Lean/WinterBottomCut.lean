import WinterMatching
import WinterSlackCenter

/-! The matching of the two layers induces coordinate projections on the
affine value space of the base. All assertions here hold without sharpness. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F C : Finset L}

theorem zero_of_positive_mass_zero (hr : A.Reached F) (hn : 1 < F.card)
    (p : StrongDual ℝ (A.Space F)) (hp : ∀ T, A.MaxFace T F → 0 ≤ p (A.axis F T))
    (hz : p (A.unitVec F) = 0) : p = 0 := by
  have h (v : A.Space F) : 0 ≤ p v := by
    obtain ⟨u,hu,rfl⟩ := has_rep v
    obtain ⟨j,hj,hm⟩ := F.exists_min_image u (Finset.card_pos.mp (Nat.zero_lt_one.trans hn))
    have he := positive_eval hr hn p hp (A.rep F u hu - (u j) • A.unitVec F) (by
      intro i hi
      rw [map_sub,map_smul,smul_eq_mul,ev_apply,ev_apply,at_rep hi,A.at_unit hi,mul_one]
      exact sub_nonneg.mpr (hm _ hi))
    simpa [hz] using he
  ext v
  exact le_antisymm (by simpa using h (-v)) (h v)

theorem dual_eq_on_axes (hr : A.Reached F) (hn : 1 < F.card)
    {p q : StrongDual ℝ (A.Space F)}
    (hp : ∀ T, A.MaxFace T F → p (A.axis F T) = q (A.axis F T)) : p = q := by
  apply sub_eq_zero.mp
  refine zero_of_positive_mass_zero hr hn _ (fun T hT => by simp [hp T hT]) ?_
  obtain ⟨w,_,e⟩ := unit_decomposition hr hn
  rw [← e,map_sum]
  exact Finset.sum_eq_zero fun T hT => by simp [hp T (mem_facets.mp hT)]

theorem TwoLevel.wall_at (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hr : A.Reached F) (hn : 1 < F.card) {x : L} (hx : x ∈ S \ F) :
    ∃ T r, A.Wall S F T r ∧ r x = 0 := by
  by_contra! h
  have one (T r) (w : A.Wall S F T r) : r x = 1 :=
    (w.coord.2 _ (Finset.mem_sdiff.mp hx).1).resolve_left (h T r w)
  obtain ⟨J,hJ⟩ := facet_at hr hn
  obtain ⟨u,wu⟩ := ht.wall hf (mem_facets.mp hJ)
  obtain ⟨y,hy,hyu⟩ := wu.hits
  let p := A.probe F x - A.probe F y
  have hp (T) (hT : A.MaxFace T F) : 0 ≤ p (A.axis F T) := by
    obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr hT.2.1.2
    obtain ⟨hif,hit⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨r,w⟩ := ht.wall hf hT
    unfold p
    rw [binary_axis hT hi w.coord.1 w.zero (w.one i hif hit),map_smul,smul_eq_mul,
      ht.delta hf hx hy w.coord.1,one T r w]
    exact mul_nonneg ((A.sl hT).2.2 _ hif hit).le
      (sub_nonneg.mpr (w.coord.effect _ (Finset.mem_sdiff.mp hy).1).2)
  have hz : p (A.unitVec F) = 0 := (ht.delta hf hx hy A.unit).trans (sub_self (1 : ℝ))
  have e := ht.delta hf hx hy wu.coord.1
  rw [show A.probe F x - A.probe F y = 0 from zero_of_positive_mass_zero hr hn p hp hz,
    one J u wu,hyu] at e
  norm_num at e

theorem RespectsRidges.bottom_cut (h : A.RespectsRidges S F C) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (hr : A.Reached F) (hn : 1 < F.card) :
    A.Cut (A.Bottom S F C) F := by
  intro u hu
  let B := A.Bottom S F C
  let m : A.Space F →ₗ[ℝ] (F → ℝ) :=
    LinearMap.pi fun i => if i.val ∈ B then A.valAt F i else 0
  have e (v : A.Space F) (i : F) : m v i = if i.val ∈ B then v.val i else 0 := by
    simp only [m,LinearMap.pi_apply]
    split
    · exact at_mem i.property v
    rfl
  suffices m (A.rep F u hu) ∈ A.Space F by
    obtain ⟨v,hv⟩ := this
    exact ⟨v.val,v.property,fun z hz =>
      (congrFun hv ⟨z,hz⟩).trans (e (A.rep F u hu) ⟨z,hz⟩)⟩
  by_contra hm
  obtain ⟨g,hg,hk⟩ := Submodule.exists_le_ker_of_notMem hm
  let p : StrongDual ℝ (A.Space F) := (g.comp m).toContinuousLinearMap
  suffices p = 0 by
    apply hg
    change p (A.rep F u hu) = 0
    rw [this]
    rfl
  apply dual_eq_on_axes hr hn
  intro T hT
  change g (m (A.axis F T)) = 0
  apply hk
  obtain ⟨r,w⟩ := ht.wall hf hT
  have he : m (A.axis F T) =
      if Colored S F C r then (A.axis F T).val else 0 := by
    ext i
    rw [e]
    by_cases hi : i.val ∈ T
    · have hz : (A.axis F T).val i = 0 := by
        rw [← at_mem i.property,at_axis hT i.property,(A.sl hT).2.1 _ hi]
      split_ifs <;> simp [hz]
    simp only [show i.val ∈ B ↔ Colored S F C r from h.support ht hf w i.property hi]
    split <;> rfl
  rw [he]
  split
  · exact (A.axis F T).property
  exact (A.Space F).zero_mem

theorem RespectsRidges.bottom_join (h : A.RespectsRidges S F C) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (hr : A.Reached F) (hn : 1 < F.card)
    (hc : C.Nonempty) (hs : C ⊂ S \ F) : A.Detaches (A.Bottom S F C) F := by
  refine ⟨?_,⟨Finset.filter_subset _ _,?_⟩,h.bottom_cut ht hf hr hn⟩
  · obtain ⟨x,hx⟩ := hc
    obtain ⟨T,r,w,h0⟩ := ht.wall_at hf hr hn (hs.1 hx)
    obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr w.facet.2.1.2
    obtain ⟨hif,hit⟩ := Finset.mem_sdiff.mp hi
    exact ⟨i,(h.support ht hf w hif hit).mpr ⟨x,hs.1 hx,hx,h0⟩⟩
  intro hb
  obtain ⟨x,hx,hxc⟩ := Finset.not_subset.mp hs.2
  obtain ⟨T,r,w,h0⟩ := ht.wall_at hf hr hn hx
  obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr w.facet.2.1.2
  obtain ⟨hif,hit⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨y,hy,hyc,hy0⟩ := (h.support ht hf w hif hit).mp (hb hif)
  exact hxc (h r w.coord w.row y hy x hx hy0 h0 hyc)

#print axioms dual_eq_on_axes
#print axioms TwoLevel.wall_at
#print axioms RespectsRidges.bottom_cut
#print axioms RespectsRidges.bottom_join
end Winter.Cloud
