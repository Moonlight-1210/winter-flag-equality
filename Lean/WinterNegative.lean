import WinterJoinStep

/-! Reflected orientation. The proof uses a single facet slack on one
summand. There is no dimension count and the complementary summand can
be arbitrary. Only extension from an exposed subset is used. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L I : Type*} {A : Cloud L} {F S B G C : Finset L}

def Masks (A : Cloud L) (B F : Finset L) : Prop :=
  ∀ u ∈ A.V, ∃ v ∈ A.V, ∀ z ∈ F, v z = if z ∈ B then u z else 0

theorem Partition.masks (P : A.Partition F I) (i : I) :
    A.Masks (F.filter (fun z => P.part z = i)) F := by
  intro u hu
  let v := A.prolong F (P.pick i (A.rep F u hu))
  refine ⟨v.val,v.property,?_⟩
  intro z hz
  rw [show v.val z = A.valAt F z (P.pick i (A.rep F u hu)) from A.prolong_val F _ _ hz,
    P.at_pick _ _ hz,at_rep hz]
  simp [hz]

theorem Masks.face (hm : A.Masks B F) (hb : B ⊆ F) (hn : B.Nonempty) : A.Ex B F := by
  obtain ⟨v,hv,he⟩ := hm _ A.unit
  refine ⟨hb,hn,1-v,A.V.sub_mem A.unit hv,?_,?_⟩
  · intro z hz
    simp [he z (hb hz),hz]
  intro z hz hn
  simp [he z hz,hn]

/-- The affine coefficients can always be adjusted to prescribe the
sum on a reflected vertical pair. The same adjustment works on all pairs. -/
theorem reflected_lift (hc : A.model.Cover) (hr : A.Reached S) (h : A.MaxFace F S)
    {p : Top F S → L} (hs : ∀ u ∈ A.V, ∀ x y : Top F S,
      u x - u y = -(u (p x) - u (p y))) {v : Func L} (hv : v ∈ A.V) :
    ∃ w ∈ A.V, (∀ z ∈ F, w z = v z) ∧ (∀ x : Top F S, w x = 1 - v (p x)) := by
  obtain ⟨t,ht,h0,h1⟩ := height_one hc hr h
  obtain ⟨y,hy⟩ := Finset.sdiff_nonempty.mpr h.2.1.2
  let a : Top F S := ⟨y,Finset.mem_sdiff.mp hy⟩
  let c := 1 - v (p a) - v a
  refine ⟨v + c • t,A.V.add_mem hv (A.V.smul_mem _ ht),?_,?_⟩
  · intro z hz
    simp [h0 z hz]
  intro x
  simp only [c,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h1 x,mul_one]
  linarith [hs v hv x a]

/-- A vertex can be separated by an objective which stays in the unit
interval on every other vertex. -/
theorem peak (hr : A.Reached B) {x z : L} (hx : x ∈ B) (hz : z ∈ B) (hneq : z ≠ x) :
    ∃ u ∈ A.V, 1 < u x ∧ ∀ w ∈ B, w ≠ x → 0 ≤ u w ∧ u w ≤ 1 := by
  obtain ⟨r,hv,h0,hp⟩ := A.exposed x (A.inside hr hx)
  obtain ⟨i,hi,hm⟩ := (B.erase x).exists_min_image r
    ⟨z,Finset.mem_erase.mpr ⟨hneq,hz⟩⟩
  obtain ⟨hi',hi⟩ := Finset.mem_erase.mp hi
  have hi0 := hp i (A.inside hr hi) hi'
  obtain ⟨j,hj,hh⟩ := B.exists_max_image r ⟨x,hx⟩
  let d := 1+r j-r i
  have hd : 0 < d := by dsimp [d]; linarith [hh i hi]
  refine ⟨d⁻¹ • ((1 + r j) • (1 : Func L) - r),
    A.V.smul_mem _ (A.V.sub_mem (A.V.smul_mem _ A.unit) hv),?_,?_⟩
  · simp only [Pi.smul_apply,Pi.sub_apply,Pi.one_apply,smul_eq_mul,mul_one,h0,sub_zero,
      inv_mul_eq_div,one_lt_div hd]
    dsimp [d]
    linarith
  intro w hw hn
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.one_apply,smul_eq_mul,mul_one,inv_mul_eq_div]
  constructor
  · exact div_nonneg (by linarith [hh w hw]) hd.le
  rw [div_le_one hd]
  dsimp [d]
  linarith [hm w (Finset.mem_erase.mpr ⟨hn,hw⟩)]

#print axioms reflected_lift
#print axioms peak
end Winter.Cloud

namespace Winter.Cloud
variable {L I : Type*} {A : Cloud L} {F S B G C : Finset L}

theorem reflected_barrier (hc : A.model.Cover) (hr : A.Reached S) (h : A.MaxFace F S)
    {p : Top F S → L} (hp : ∀ x, p x ∈ F)
    (hs : ∀ u ∈ A.V, ∀ x y : Top F S, u x - u y = -(u (p x) - u (p y)))
    (hm : A.Masks B F) (hbf : B ⊆ F) (hf : A.MaxFace G B)
    {x : L} (hx : x ∈ B) (hxg : x ∉ G) (hmiss : ∀ z, p z ≠ x)
    (j k : Top F S) (hjb : p j ∈ B) (hjg : p j ∉ G) (hk : p k ∉ B) : False := by
  have hb := reached_of_ex (.step hr h) (hm.face hbf ⟨x,hx⟩)
  obtain ⟨t,ht,h0,h1⟩ := height_one hc hb hf
  obtain ⟨b,hb',he⟩ := hm _ (A.V.sub_mem A.unit ht)
  obtain ⟨w,hw,hw0,hw1⟩ := reflected_lift hc hr h hs (A.V.sub_mem A.unit hb')
  have hwf (z) (hz : z ∈ F) : w z = if z ∈ G then 0 else 1 := by
    rw [hw0 z hz,Pi.sub_apply,Pi.one_apply,he z hz]
    by_cases hg : z ∈ G
    · simp [hf.1.1 hg,h0 z hg,hg]
    by_cases hzb : z ∈ B
    · simp [hg,hzb,show t z = 1 from h1 ⟨z,hzb,hg⟩]
    simp [hg,hzb]
  have hwt (z : Top F S) : w z = if p z ∈ G then 1 else 0 := by
    rw [hw1 z,← hw0 _ (hp z),hwf _ (hp z)]
    split <;> simp
  have hwpos (z) (hz : z ∈ S) : 0 ≤ w z := by
    by_cases hzf : z ∈ F
    · rw [hwf _ hzf]
      split <;> norm_num
    rw [show w z = _ from hwt ⟨z,hz,hzf⟩]
    split <;> norm_num
  have hwj : w j = 0 := by rw [hwt j,if_neg hjg]
  have hwk : w k = 0 := by rw [hwt k,if_neg (fun h' => hk (hf.1.1 h'))]
  have hxz := A.zeros hw hwpos j.2.1 hwj
  obtain ⟨u,hu,hux,hue⟩ := peak hb hx hjb (hmiss j)
  obtain ⟨d,hd,hde⟩ := hm _ hu
  obtain ⟨f,hf',hf0,hf1⟩ := reflected_lift hc hr h hs hd
  have hfe : Effect (S.filter (fun z => w z = 0)) f := by
    intro z hz
    obtain ⟨hz,hz0⟩ := Finset.mem_filter.mp hz
    by_cases hzf : z ∈ F
    · have hg : z ∈ G := by
        by_contra hn
        rw [hwf _ hzf,if_neg hn] at hz0
        exact one_ne_zero hz0
      rw [hf0 _ hzf,hde _ hzf,if_pos (hf.1.1 hg)]
      exact hue _ (hf.1.1 hg) (fun he' => hxg (he' ▸ hg))
    let a : Top F S := ⟨z,hz,hzf⟩
    rw [show f z = 1-d (p a) from hf1 a,hde _ (hp a)]
    split
    · next hm' =>
        obtain ⟨hl,hu'⟩ := hue _ hm' (hmiss a)
        constructor <;> linarith
    simp
  obtain ⟨v,hv,hve,hvf⟩ := extend_exposed hc hr hxz hf' hfe
  have eq (z) (hz : z ∈ G) : (v-d) z = 0 := by
    have hz' := hbf (hf.1.1 hz)
    rw [Pi.sub_apply,hvf _ (Finset.mem_filter.mpr
      ⟨h.1.1 hz',by rw [hwf _ hz',if_pos hz]⟩),hf0 _ hz',sub_self]
  obtain ⟨c,hc'⟩ := A.proportional hf (A.V.sub_mem hv hd) eq
  have htop := hs _ hv j k
  rw [hvf _ (Finset.mem_filter.mpr ⟨j.2.1,hwj⟩),
    hvf _ (Finset.mem_filter.mpr ⟨k.2.1,hwk⟩),hf1 j,hf1 k,hde _ (hp k),if_neg hk] at htop
  have hj' := hc' (p j) hjb
  rw [Pi.sub_apply] at hj'
  have hc0 : 0 ≤ c := by
    by_contra! hn
    linarith [mul_neg_of_neg_of_pos hn ((A.sl hf).2.2 _ hjb hjg),
      (hve _ (h.1.1 (hp k))).1]
  have he' := hc' _ hx
  rw [Pi.sub_apply,hde _ (hbf hx),if_pos hx] at he'
  linarith [mul_nonneg hc0 ((A.sl hf).2.2 _ hx hxg).le,(hve _ (h.1.1 (hbf hx))).2]

#print axioms reflected_barrier
end Winter.Cloud

namespace Winter.Cloud
variable {L I : Type*} {A : Cloud L} {F S B G C : Finset L}

def maskSpace (A : Cloud L) (C B : Finset L) : Submodule ℝ (Func L) where
  carrier := {u | ∃ v ∈ A.V, ∀ z ∈ B, v z = if z ∈ C then u z else 0}
  zero_mem' := ⟨0,A.V.zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨v,hv,he⟩ ⟨w,hw,hd⟩
    refine ⟨v+w,A.V.add_mem hv hw,fun z hz => ?_⟩
    by_cases hc : z ∈ C <;> simp [he z hz,hd z hz,hc]
  smul_mem' := by
    rintro c _ ⟨v,hv,he⟩
    exact ⟨c • v,A.V.smul_mem c hv,fun z hz => by simp [he z hz]⟩

theorem mem_mask_congr {u w : Func L} (hw : w ∈ A.maskSpace C B)
    (he : ∀ z ∈ B, w z = u z) : u ∈ A.maskSpace C B := by
  obtain ⟨v,hv,hd⟩ := hw
  exact ⟨v,hv,fun z hz => by rw [hd z hz,he z hz]⟩

/-- No slack crosses a cut. The constant lies in the mask space by the
proved pyramid balance. All other affine functions follow by incident span. -/
theorem detach_of_slacks (hr : A.Reached B) (hn : C.Nonempty) (hsub : C ⊂ B)
    (hd : ∀ G, A.MaxFace G B → A.slack G B ∈ A.maskSpace C B) : A.Detaches C B := by
  obtain ⟨i,hi⟩ := hn
  have hb := hsub.1 hi
  have hs : 1 < B.card := lt_of_le_of_lt
    (Finset.card_pos.mpr (show C.Nonempty from ⟨i,hi⟩)) (Finset.card_lt_card hsub)
  obtain ⟨R,hR⟩ := A.coordinates B
  let k (G) := A.primal G / A.jacAt B R hR G
  let d := (A.rankV B : ℝ) * A.primal B
  have dp : 0 < d := mul_pos (by exact_mod_cast A.rank_pos ⟨i,hb⟩)
    (content_pos A.primal_balance (fun _ _ h => (A.primal_point h).1) hr ⟨i,hb⟩)
  let D := A.maskSpace C B
  have hm : (∑ G ∈ A.facets B, k G • A.slack G B) ∈ D :=
    D.sum_mem fun G hg => D.smul_mem _ (hd _ (mem_facets.mp hg))
  have h1 : (1 : Func L) ∈ D := by
    refine mem_mask_congr (D.smul_mem d⁻¹ hm) ?_
    intro z hz
    simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,Pi.one_apply]
    change d⁻¹ * (∑ G ∈ A.facets B, A.primal G / A.jacAt B R hR G * A.slack G B z) = 1
    rw [A.primal_balance _ hr hs R hR z hz]
    exact inv_mul_cancel₀ dp.ne'
  refine ⟨⟨i,hi⟩,hsub,?_⟩
  intro u hu
  obtain ⟨w,hw,he⟩ := A.incident_span hr hb D h1 (fun G hg _ => hd G hg) _ hu
  exact mem_mask_congr hw he

theorem reflected_split (hc : A.model.Cover) (hr : A.Reached S) (h : A.MaxFace F S)
    {p : Top F S → L} (hp : ∀ x, p x ∈ F)
    (hs : ∀ u ∈ A.V, ∀ x y : Top F S, u x - u y = -(u (p x) - u (p y)))
    (hm : A.Masks B F) (hbf : B ⊆ F) (k : Top F S) (hk : p k ∉ B)
    (hn : C.Nonempty) (hsub : C ⊂ B) (he : ∀ z ∈ B, z ∈ C ↔ ∃ x, p x = z) :
    A.Detaches C B := by
  apply detach_of_slacks (reached_of_ex (.step hr h)
    (hm.face hbf (hn.mono hsub.1))) hn hsub
  intro G hg
  by_cases hd : ∀ z ∈ C, z ∈ G
  · refine ⟨0,A.V.zero_mem,fun z _ => ?_⟩
    by_cases hz : z ∈ C
    · simp [hz,(A.sl hg).2.1 z (hd _ hz)]
    simp [hz]
  push Not at hd
  obtain ⟨z,hz,hzg⟩ := hd
  have hzb := hsub.1 hz
  obtain ⟨j,rfl⟩ := (he _ hzb).mp hz
  refine ⟨A.slack G B,(A.sl hg).1,fun x hx => ?_⟩
  by_cases hxc : x ∈ C
  · rw [if_pos hxc]
  rw [if_neg hxc]
  apply (A.sl hg).2.1
  by_contra hxg
  exact reflected_barrier hc hr h hp hs hm hbf hg hx hxg
    (fun y hy => hxc ((he x hx).mpr ⟨y,hy⟩)) j k hzb hzg hk

#print axioms detach_of_slacks
#print axioms reflected_split
end Winter.Cloud

namespace Winter.Cloud.Partition
variable {L I : Type*} {A : Cloud L} {F S : Finset L}
open Set

theorem negative_full (P : A.Partition F I) {a b : I} (hne : a ≠ b)
    (hc : A.model.Cover) (hr : A.Reached S) (h : A.MaxFace F S)
    {p : Top F S → L} (hp : ∀ x, p x ∈ F)
    (ho : Function.Surjective (fun x => P.part (p x)))
    (hs : ∀ u ∈ A.V, ∀ x y : Top F S, u x - u y = -(u (p x) - u (p y)))
    (hi : ∀ i C, ¬ A.Detaches C (F.filter (fun z => P.part z = i))) :
    ∀ z ∈ F, z ∈ range p := by
  intro z hz
  by_contra hm
  let i := P.part z
  let B := F.filter (fun w => P.part w = i)
  let C := B.filter (fun w => w ∈ range p)
  obtain ⟨j,hj⟩ := ho i
  obtain ⟨k,hk⟩ := WinterBlocks.Data.other_class (i := i) hne ho
  have hkn : p k ∉ B := fun hn => hk (Finset.mem_filter.mp hn).2.symm
  have hn : C.Nonempty := ⟨p j,Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨hp j,hj⟩,mem_range_self j⟩⟩
  have hsub : C ⊂ B := ⟨Finset.filter_subset _ _,fun sub =>
    hm (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hz,rfl⟩))).2⟩
  apply hi i C
  exact reflected_split hc hr h hp hs (P.masks i) (Finset.filter_subset _ _) k hkn hn hsub
    (fun w hw => ⟨fun h' => (Finset.mem_filter.mp h').2,fun h' => Finset.mem_filter.mpr ⟨hw,h'⟩⟩)

#print axioms negative_full
end Winter.Cloud.Partition
