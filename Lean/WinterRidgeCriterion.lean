import WinterRidgeGlue
import WinterGluedCenter

/-! The graph on omitted vertices joins two of them when a facet
adjacent to the base contains both. Its nontrivial cuts without
crossing edges are exactly the traces of free sum decompositions. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F C B D T : Finset L} {r : Func L}
  {c : StrongDual ℝ (A.Space S)}

structure RidgeCut (A : Cloud L) (S F C : Finset L) : Prop where
  nonempty : C.Nonempty
  proper : C ⊂ S \ F
  separated : ∀ x ∈ C, ∀ y ∈ S \ F, y ∉ C → A.RidgeSeparated S F x y

theorem TwoLevel.lift_wall (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hT : A.MaxFace T F) {G} (hg : A.MaxFace G S)
    (he : ∀ i ∈ F, i ∈ G ↔ i ∈ T) :
    ∃ r, A.Wall S F T r ∧ ∀ i ∈ S, r i = 0 ↔ i ∈ G := by
  obtain ⟨r,hr,h0,h1⟩ := ht hg
  have hn : ¬ G ⊆ F := by
    intro hs
    have hh := hg.2.2 _ hf.1 hs hf.2.1
    exact hT.2.1.2 (fun i hi => (he i hi).mp (hh hi))
  obtain ⟨z,hz,hzf⟩ := Finset.not_subset.mp hn
  refine ⟨r,⟨hT,⟨hr,fun i hi => if h : i ∈ G then Or.inl (h0 i h)
    else Or.inr (h1 i hi h)⟩,fun i hi => h0 i ((he i (hT.1.1 hi)).mpr hi),
    fun i hi hin => h1 i (hf.1.1 hi) (mt (he i hi).mp hin),
    ⟨z,Finset.mem_sdiff.mpr ⟨hg.1.1 hz,hzf⟩,h0 z hz⟩⟩,fun i hi => ⟨?_,h0 i⟩⟩
  intro h
  by_contra he'
  exact zero_ne_one (h.symm.trans (h1 _ hi he'))

theorem Wall.ambient (w : A.Wall S F T r) (ht : A.TwoLevel S) (hf : A.MaxFace F S) :
    ∃ G, A.MaxFace G S ∧ (∀ i ∈ F, i ∈ G ↔ i ∈ T) ∧ ∀ i ∈ S, r i = 0 ↔ i ∈ G := by
  obtain ⟨G,hg,he⟩ := hf.1.lift_facet w.facet
  obtain ⟨u,wu,eu⟩ := ht.lift_wall hf w.facet hg he
  refine ⟨G,hg,he,fun i hi => ?_⟩
  suffices r i = u i by rw [this,eu i hi]
  by_cases h : i ∈ F
  · by_cases h' : i ∈ T
    · rw [w.zero i h',wu.zero i h']
    rw [w.one i h h',wu.one i h h']
  exact w.unique wu ht hf (Finset.mem_sdiff.mpr ⟨hi,h⟩)

theorem RidgeCut.respects (h : A.RidgeCut S F C) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) : A.RespectsRidges S F C := by
  rintro r hr ⟨_,T,hT,h0,h1⟩ x hx y hy ex ey hxc
  by_contra hyc
  have w : A.Wall S F T r := ⟨hT,hr,h0,h1,x,hx,ex⟩
  obtain ⟨_,hg,he,eg⟩ := w.ambient ht hf
  exact h.separated x hxc y hy hyc hT hg he
    ((eg _ (Finset.mem_sdiff.mp hx).1).mp ex) ((eg _ (Finset.mem_sdiff.mp hy).1).mp ey)

theorem RespectsRidges.ridgeCut (h : A.RespectsRidges S F C) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (hc : C.Nonempty) (hs : C ⊂ S \ F) : A.RidgeCut S F C := by
  refine ⟨hc,hs,?_⟩
  intro x hx y hy hyc T G hT hg he hxg hyg
  obtain ⟨r,w,e⟩ := ht.lift_wall hf hT hg he
  exact hyc (h r w.coord w.row x (hs.1 hx) y hy ((e _ (hg.1.1 hxg)).mpr hxg)
    ((e _ (hg.1.1 hyg)).mpr hyg) hx)

theorem Glued.ridgeCut (h : A.Glued S B D c) (hf : A.MaxFace F S) : A.RidgeCut S F (B \ F) := by
  refine ⟨h.omitted_left hf,⟨Finset.sdiff_subset_sdiff h.sub_left (Finset.Subset.refl F),?_⟩,?_⟩
  · intro hs
    obtain ⟨y,hy⟩ := h.symm.omitted_left hf
    obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
    exact Finset.disjoint_left.mp h.disjoint
      (Finset.mem_sdiff.mp (hs (Finset.mem_sdiff.mpr ⟨h.sub_right hy,hyf⟩))).1 hy
  intro x hx y hy hyb
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  have hyd := (h.cases hy).resolve_left (fun hy' => hyb (Finset.mem_sdiff.mpr ⟨hy',hyf⟩))
  exact h.ridge_separated hf hx (Finset.mem_sdiff.mpr ⟨hyd,hyf⟩)

theorem RidgeCut.large (h : A.RidgeCut S F C) (ht : A.TwoLevel S)
    (hr : A.Reached S) (hf : A.MaxFace F S) : 1 < F.card := by
  obtain ⟨x,hxc⟩ := h.nonempty
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp (h.proper.1 hxc)
  obtain ⟨y,hy,hyc⟩ := Finset.not_subset.mp h.proper.2
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  by_contra! hn
  apply separates hr x hx y hy (fun e => hyc (e ▸ hxc))
  ext v
  obtain ⟨u,hu,rfl⟩ := has_rep v
  obtain ⟨i,hi⟩ := hf.1.2.1
  have e (j) (hj : j ∈ F) : u j = (u i • (1 : Func L)) j := by
    rw [Finset.card_le_one.mp hn j hj i hi,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
  have he := ht.equal_diff hf hx hxf hy hyf hu (A.V.smul_mem _ A.unit) e
  rw [at_rep hx,at_rep hy]
  simpa [sub_eq_zero] using he

theorem RidgeCut.glued (h : A.RidgeCut S F C) (ht : A.TwoLevel S)
    (hr : A.Reached S) (hf : A.MaxFace F S) :
    ∃ c, A.Glued S (A.Side S F C) (S \ A.Side S F C) c :=
  (h.respects ht hf).glued ht hf (.step hr hf) (h.large ht hr hf) h.nonempty h.proper

theorem TwoLevel.ridge_criterion (ht : A.TwoLevel S) (hr : A.Reached S)
    (hf : A.MaxFace F S) :
    A.RidgeCut S F C ↔ ∃ B D c, A.Glued S B D c ∧ B \ F = C := by
  constructor
  · intro h
    obtain ⟨c,hg⟩ := h.glued ht hr hf
    refine ⟨_,_,c,hg,?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨hi,hif⟩ := Finset.mem_sdiff.mp hi
      exact (Finset.mem_union.mp hi).resolve_left (fun e => hif (Finset.mem_filter.mp e).1)
    exact fun hi => Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hi,
      (Finset.mem_sdiff.mp (h.proper.1 hi)).2⟩
  rintro ⟨B,D,c,hg,rfl⟩
  exact hg.ridgeCut hf

#print axioms RidgeCut.glued
#print axioms TwoLevel.ridge_criterion
end Winter.Cloud
