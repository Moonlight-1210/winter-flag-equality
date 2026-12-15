import WinterJoinStep

/-!
The unreflected orientation. An omitted bottom vertex first produces
a violated facet inequality at its virtual translate. Coverage forces
each such slack to restrict to the indicator of the selected set. A
vertical pair then makes the omitted vertices detach inside their part.
-/
noncomputable section
open scoped Classical
open Set WinterBlocks AffineExtension
namespace Winter.Cloud
variable {L I : Type*} {A : Cloud L} {F S : Finset L}

private theorem omitted_facet (hr : A.Reached S) (h : A.MaxFace F S)
    (p : Top F S → L) (hp : ∀ x, p x ∈ F) {z : L} (hz : z ∈ F)
    (ho : z ∉ range p) :
    ∃ G, A.MaxFace G S ∧ ∃ y : Top F S,
      A.slack G S z + A.slack G S y < A.slack G S (p y) := by
  have hz' := h.1.1 hz
  obtain ⟨f,hf,hfz,hpos⟩ := A.exposed z (A.inside hr hz')
  obtain ⟨c,hc,y,hy,hn,he⟩ := A.reduce h f
  let Y : Top F S := ⟨y,hy,hn⟩
  have hp' := h.1.1 (hp Y)
  let u := f - c • A.slack F S
  have hu : u ∈ A.V := A.V.sub_mem hf (A.V.smul_mem c (A.sl h).1)
  have hb (x : L) (hx : x ∈ F) : u x = f x := by simp [u,(A.sl h).2.1 x hx]
  have hpos' (x : L) (hx : x ∈ S) : 0 ≤ A.ev S x (A.rep S u hu) := by
    rw [ev_apply,at_rep hx]
    by_cases hx' : x ∈ F
    · rw [hb x hx']
      by_cases he' : x = z
      · rw [he',hfz]
      exact (hpos x (A.inside hr hx) he').le
    exact hc x hx hx'
  let w := A.ev S z + A.ev S y - A.ev S (p Y)
  have hs : 1 < S.card := Finset.one_lt_card.mpr ⟨z,hz',y,hy,fun e => hn (e ▸ hz)⟩
  by_contra! hall
  have ha (G : Finset L) (hg : A.MaxFace G S) : 0 ≤ w (A.axis S G) := by
    simp only [w,_root_.sub_apply,_root_.add_apply,ev_apply,
      at_axis hg hz',at_axis hg hy,at_axis hg hp']
    exact sub_nonneg.mpr (hall G hg Y)
  have hw := positive_eval hr hs w ha _ hpos'
  have hy0 : u y = 0 := he
  simp only [w,_root_.sub_apply,_root_.add_apply,ev_apply,
    at_rep hz',at_rep hy,at_rep hp',hb z hz,hb _ (hp Y),hfz,hy0] at hw
  linarith [hpos (p Y) (A.inside hr hp') (fun e => ho ⟨Y,e⟩)]

namespace Partition
variable (P : A.Partition F I)

theorem mask (i : I) {u : Func L} (hu : u ∈ A.V) :
    ∃ v ∈ A.V, ∀ z ∈ F, v z = if P.part z = i then u z else 0 := by
  let v := A.prolong F (P.pick i (A.rep F u hu))
  refine ⟨v.val,v.property,?_⟩
  intro z hz
  rw [show v.val z = A.valAt F z (P.pick i (A.rep F u hu)) from A.prolong_val _ _ _ hz,
    P.at_pick _ _ hz,at_rep hz]

variable (hc : A.model.Cover) (hr : A.Reached S) (h : A.MaxFace F S)
    (p : Top F S → L) (hp : ∀ x, p x ∈ F)
    (ho : Function.Surjective (fun x => P.part (p x)))
    (hd : ∀ u ∈ A.V, ∀ x y : Top F S, u x - u y = u (p x) - u (p y))

include hc hr h hd

theorem positive_tilt {u : Func L} (hu : u ∈ A.V) (r : ℝ) :
    ∃ v ∈ A.V, (∀ z ∈ F, v z = u z) ∧ ∀ x : Top F S, v x = u (p x) + r := by
  obtain ⟨t,ht,h0,h1⟩ := height_one hc hr h
  obtain ⟨y,hy⟩ := Finset.sdiff_nonempty.mpr h.2.1.2
  let Y : Top F S := ⟨y,Finset.mem_sdiff.mp hy⟩
  let c := u (p Y) + r - u Y
  refine ⟨u + c • t,A.V.add_mem hu (A.V.smul_mem c ht),?_,?_⟩
  · intro z hz
    simp [h0 z hz]
  intro x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h1 x,mul_one,c]
  linarith [hd _ hu x Y]

include hp

private theorem separating_bit {z : L} (hz : z ∈ F) (hz' : z ∉ range p) :
    ∃ G, A.MaxFace G S ∧ ∃ b ∈ A.V, (∀ x ∈ S, b x = 0 ∨ b x = 1) ∧
      (∀ x ∈ G, b x = 0) ∧ b z = 0 ∧ ∀ x, b (p x) = 1 := by
  obtain ⟨G,hg,y,hy⟩ := omitted_facet hr h p hp hz hz'
  obtain ⟨m,hm,ht⟩ := two_levels hc hr hg
  let b := m⁻¹ • A.slack G S
  have hb : b ∈ A.V := A.V.smul_mem _ (A.sl hg).1
  have h0 (x : L) (hx : x ∈ G) : b x = 0 := by simp [b,(A.sl hg).2.1 x hx]
  have he (x : L) (hx : x ∈ S) : b x = 0 ∨ b x = 1 := by
    by_cases h' : x ∈ G
    · exact Or.inl (h0 x h')
    exact Or.inr (by simp [b,ht x hx h',hm.ne'])
  have hlt : b z + b y < b (p y) := by
    simp only [b,Pi.smul_apply,smul_eq_mul,← mul_add]
    exact mul_lt_mul_of_pos_left hy (inv_pos.mpr hm)
  have hlo (x : L) (hx : x ∈ S) : 0 ≤ b x := by rcases he x hx with e|e <;> simp [e]
  have hhi (x : L) (hx : x ∈ S) : b x ≤ 1 := by rcases he x hx with e|e <;> simp [e]
  have hz0 := (he z (h.1.1 hz)).resolve_right (by
    intro h1; linarith [hlo y y.2.1,hhi (p y) (h.1.1 (hp y))])
  have hy0 := (he y y.2.1).resolve_right (by
    intro h1; linarith [hhi (p y) (h.1.1 (hp y))])
  have hy1 := (he (p y) (h.1.1 (hp y))).resolve_left (by intro h1; linarith)
  refine ⟨G,hg,b,hb,he,h0,hz0,fun x => ?_⟩
  exact (he (p x) (h.1.1 (hp x))).resolve_left (by
    intro h0'; linarith [hd _ hb x y,hlo x x.2.1])

variable {a b₀ : I} (hne : a ≠ b₀)
include ho hne

/-- Every violated normalized facet slack has exactly the selected bottom
vertices as its positive support. -/
theorem positive_indicator {z : L} (hz : z ∈ F) (hz' : z ∉ range p) :
    ∃ b ∈ A.V, (∀ x ∈ F, b x = 0 ∨ b x = 1) ∧
      (∀ x, b (p x) = 1) ∧ ∀ x ∈ F, x ∉ range p → b x = 0 := by
  obtain ⟨G,hg,b,hb,he,h0,_,h1⟩ := separating_bit hc hr h p hp hd hz hz'
  refine ⟨b,hb,fun x hx => he _ (h.1.1 hx),h1,?_⟩
  intro x hx hxo
  by_contra hnx
  have hbx := (he _ (h.1.1 hx)).resolve_left hnx
  obtain ⟨_,_,k,hk,hke,_,hkx,hk1⟩ := separating_bit hc hr h p hp hd hx hxo
  obtain ⟨y,hy⟩ := Data.other_class (i := P.part x) hne ho
  obtain ⟨f,hf,hf'⟩ := P.mask (P.part x) (A.V.sub_mem (A.V.smul_mem (3:ℝ) hb) hk)
  obtain ⟨g,hg',hgb,hgt⟩ := positive_tilt hc hr h p hd
    (A.V.sub_mem hf (A.V.smul_mem (2:ℝ) hb)) (1/2)
  have hgy : g (p y) = -2 := by
    simp [hgb _ (hp y),hf' _ (hp y),hy.symm,h1]
  have hgx : g x = 1 := by
    simp [hgb x hx,hf' x hx,hbx,hkx]
    norm_num
  obtain ⟨w,hw,hl⟩ := hc (show A.model.facet G S from ⟨hr,hg⟩)
    g hg' (p y) (h.1.1 (hp y)) x (h.1.1 hx)
  have hbnd : -2 < g w ∧ g w < 1 := by
    by_cases hwf : w ∈ F
    · rw [hgb w hwf]
      simp only [Pi.sub_apply,hf' w hwf,Pi.smul_apply,smul_eq_mul,h0 w hw]
      split <;> rcases hke w (hg.1.1 hw) with e|e <;> norm_num [e]
    let W : Top F S := ⟨w,hg.1.1 hw,hwf⟩
    rw [show g w = _ from hgt W]
    simp only [Pi.sub_apply,hf' _ (hp W),Pi.smul_apply,smul_eq_mul,h1 W,hk1 W]
    split <;> norm_num
  rcases hl with hl|hl <;> linarith

private theorem projection_effect (i : I) {b : Func L} (hb : b ∈ A.V)
    (he : ∀ x ∈ F, b x = 0 ∨ b x = 1)
    (h1 : ∀ x, b (p x) = 1) (h0 : ∀ x ∈ F, x ∉ range p → b x = 0)
    {u : Func L} (hu : u ∈ A.V) (hu' : Effect F u) :
    ∃ v ∈ A.V, ∀ x ∈ F, P.part x = i → v x = if x ∈ range p then 0 else u x := by
  obtain ⟨y,hy⟩ := Data.other_class (i := i) hne ho
  obtain ⟨w,hw,hw'⟩ := P.mask i hb
  obtain ⟨r,hr',hrb,hrt⟩ := positive_tilt hc hr h p hd hw 0
  have hbot (x : L) (hx : x ∈ F) : r x = if P.part x = i then b x else 0 :=
    (hrb x hx).trans (hw' x hx)
  have htop (x : Top F S) : r x = if P.part (p x) = i then 1 else 0 := by
    rw [hrt,hw' _ (hp x),h1,add_zero]
  have hnonneg (x : L) (hx : x ∈ S) : 0 ≤ r x := by
    by_cases hxf : x ∈ F
    · rw [hbot x hxf]
      split <;> rcases he x hxf with e|e <;> simp [e]
    rw [show r x = _ from htop ⟨x,hx,hxf⟩]
    split <;> norm_num
  let Z := S.filter (fun x => r x = 0)
  have hyb : p y ∈ Z := Finset.mem_filter.mpr
    ⟨h.1.1 (hp y), by rw [hbot _ (hp y),if_neg hy.symm]⟩
  have hyt : y.val ∈ Z := Finset.mem_filter.mpr
    ⟨y.2.1, by rw [htop y,if_neg hy.symm]⟩
  have hz : A.Ex Z S := A.zeros hr' hnonneg (h.1.1 (hp y)) (Finset.mem_filter.mp hyb).2
  obtain ⟨f,hf,hf'⟩ := P.mask i hu
  obtain ⟨g,hg,hgb,hgt⟩ := positive_tilt hc hr h p hd hf 1
  have gbot (x : L) (hx : x ∈ F) : g x = if P.part x = i then u x else 0 :=
    (hgb x hx).trans (hf' x hx)
  have gtop (x : Top F S) (hx : x.val ∈ Z) : g x = 1 := by
    have hn : P.part (p x) ≠ i := by
      intro heq
      have hh := (Finset.mem_filter.mp hx).2
      rw [htop x,if_pos heq] at hh
      exact one_ne_zero hh
    rw [hgt,hf' _ (hp x),if_neg hn,zero_add]
  have hge : Effect Z g := by
    intro x hx
    by_cases hxf : x ∈ F
    · rw [gbot _ hxf]
      split
      · exact hu' x hxf
      norm_num
    rw [show g x = 1 from gtop ⟨x,hz.1 hx,hxf⟩ hx]
    norm_num
  obtain ⟨v,hv,hve,hvz⟩ := extend_exposed hc hr hz hg hge
  have hvy : v y = 1 := (hvz _ hyt).trans (gtop y hyt)
  have hvp : v (p y) = 0 := (hvz _ hyb).trans ((gbot _ (hp y)).trans (if_neg hy.symm))
  refine ⟨v,hv,?_⟩
  intro x hx hxi
  split
  · rename_i hsel
    obtain ⟨z,rfl⟩ := hsel
    linarith [(hve z z.2.1).2,(hve (p z) (h.1.1 (hp z))).1,hd _ hv z y]
  · rename_i hout
    have hzx : x ∈ Z := Finset.mem_filter.mpr
      ⟨h.1.1 hx, by rw [hbot _ hx,if_pos hxi,h0 x hx hout]⟩
    exact (hvz _ hzx).trans ((gbot _ hx).trans (if_pos hxi))


/-- A missed vertex forces a proper join decomposition of its own part.
The detached summand is exactly the set of missed vertices in the part. -/
theorem positive_detaches {z : L} (hz : z ∈ F) (hz' : z ∉ range p) :
    A.Detaches ((F.filter (fun x => P.part x = P.part z)).filter (fun x => x ∉ range p))
      (F.filter (fun x => P.part x = P.part z)) := by
  obtain ⟨b,hb,he,h1,h0⟩ := P.positive_indicator hc hr h p hp ho hd hne hz hz'
  obtain ⟨y,hy⟩ := ho (P.part z)
  refine ⟨⟨z,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz,rfl⟩,hz'⟩⟩,
    ⟨Finset.filter_subset _ _,?_⟩,?_⟩
  · intro hsub
    exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hp y,hy⟩))).2 ⟨y,rfl⟩
  intro u hu
  let f := (1/2:ℝ) • (1 : Func L)
  have hf : f ∈ A.V := A.V.smul_mem _ A.unit
  have hf' : Effect F f := fun _ _ => by norm_num [f]
  obtain ⟨t,ht,ht',_⟩ := Model.perturb (u := u) hf' (by
    intro x hx
    have := hx.2
    norm_num [f] at this)
  obtain ⟨v,hv,hv'⟩ := P.projection_effect hc hr h p hp ho hd hne (P.part z)
    hb he h1 h0 (A.V.add_mem hf (A.V.smul_mem t hu)) ht'
  refine ⟨t⁻¹ • (v - (1/2:ℝ) • (1 - b)),A.V.smul_mem _ (A.V.sub_mem hv
    (A.V.smul_mem _ (A.V.sub_mem A.unit hb))),?_⟩
  intro x hx
  obtain ⟨hxf,hxi⟩ := Finset.mem_filter.mp hx
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.one_apply,smul_eq_mul,hv' x hxf hxi,
    Finset.mem_filter,hxf,hxi,and_self,true_and]
  by_cases hs : x ∈ range p
  · obtain ⟨y,rfl⟩ := hs
    simp [show p y ∈ range p from ⟨y,rfl⟩,h1]
  simp [hs,h0 x hxf hs,f,ht.ne']

/-- With join-indecomposable parts the unreflected layer is a full copy
of the bottom. No upper-layer independence assumption is needed. -/
theorem positive_full
    (hind : ∀ i C, ¬ A.Detaches C (F.filter (fun x => P.part x = i))) :
    ∀ z ∈ F, ∃ x, p x = z := by
  intro z hz
  by_contra hn
  exact hind _ _ (P.positive_detaches hc hr h p hp ho hd hne hz hn)

#print axioms positive_indicator
#print axioms positive_detaches
#print axioms positive_full
end Partition
end Winter.Cloud






