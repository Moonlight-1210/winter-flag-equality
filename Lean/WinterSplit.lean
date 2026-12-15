import WinterSlices

/-!
A product factor of a single height block splits off the whole fibre product.
The only input on the bottom slice is its actual affine codimension one.
The argument allows either factor to carry the height coordinate.
-/

noncomputable section
open Set Module
namespace WinterSlices
variable {E F X Y : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

def basePlane (K : Set (ℝ × E)) := {p ∈ K | p.1 = 0}

private theorem vanishes [FiniteDimensional ℝ E] {K : Set (ℝ × E)}
    (hr : adim (basePlane K) + 1 = adim K)
    {p q : ℝ × E} (hp : p ∈ basePlane K) (hq : q ∈ K) (hne : q.1 ≠ 0)
    (g : ℝ × E →ᵃ[ℝ] ℝ) (hb : ∀ x ∈ basePlane K, g x = 0) (hg : g q = 0) :
    ∀ x ∈ K, g x = 0 := by
  let M := vectorSpan ℝ (basePlane K)
  have hm : M ≤ LinearMap.ker (LinearMap.fst ℝ ℝ E) := by
    unfold M
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp,Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    change x.1 - p.1 = 0
    rw [hp.2,hx.2,sub_zero]
  have hn : q-p ∉ M := by
    intro h
    have he : q.1-p.1 = 0 := hm h
    exact hne ((sub_eq_zero.mp he).trans hp.2)
  have he : M ⊔ Submodule.span ℝ {q-p} = vectorSpan ℝ K := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le (vectorSpan_mono ℝ (fun _ hx => hx.1))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (vsub_mem_vectorSpan ℝ hq hp.1))) ?_
    rw [Submodule.finrank_sup_span_singleton hn]
    exact hr
  have hker (x) (hx : g x = 0) : x-p ∈ LinearMap.ker g.linear := by
    have h := g.linearMap_vsub x p
    rw [vsub_eq_sub,vsub_eq_sub,hx,hb _ hp,sub_zero] at h
    exact h
  have hw : vectorSpan ℝ K ≤ LinearMap.ker g.linear := by
    rw [← he]
    refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr (hker q hg))
    unfold M
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp,Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    exact hker _ (hb _ hx)
  intro x hx
  have h0 : g.linear (x -ᵥ p) = 0 := hw (vsub_mem_vectorSpan ℝ hx hp.1)
  rwa [g.linearMap_vsub,vsub_eq_sub,hb _ hp,sub_zero] at h0

private theorem rectangle (e : ℝ × E ≃ᵃ[ℝ] X × Y) (x a : X) (y b : Y) :
    (e.symm (x,y)).1 - (e.symm (x,b)).1 =
    (e.symm (a,y)).1 - (e.symm (a,b)).1 := by
  have eq : (x,y) -ᵥ (x,b) = (a,y) -ᵥ (a,b) := by simp [vsub_eq_sub]
  have h := congrArg e.symm.toAffineMap.linear eq
  rw [AffineMap.linearMap_vsub,AffineMap.linearMap_vsub,vsub_eq_sub,vsub_eq_sub] at h
  exact congrArg Prod.fst h

variable {K : Set (ℝ × E)} {R : Set (ℝ × F)} {S : Set X} {T : Set Y}

private theorem inprod (e : ℝ × E ≃ᵃ[ℝ] X × Y) (h : e '' K = S ×ˢ T) (x : X) (y : Y) :
    e.symm (x,y) ∈ K ↔ x ∈ S ∧ y ∈ T := by
  constructor
  · intro he
    have hb : e (e.symm (x,y)) ∈ S ×ˢ T := h ▸ mem_image_of_mem e he
    rw [e.apply_symm_apply] at hb
    exact hb
  · intro hx
    have he : (x,y) ∈ e '' K := h.symm ▸ (show (x,y) ∈ S ×ˢ T from hx)
    obtain ⟨p,hp,he⟩ := he
    rwa [← he,e.symm_apply_apply]

/-- A supporting slice of codimension one in a product contains an entire
copy of one of the two factors. No irreducibility assumption is made. -/
theorem base_factor [FiniteDimensional ℝ E]
    (e : ℝ × E ≃ᵃ[ℝ] X × Y) (h : e '' K = S ×ˢ T)
    (hn : ∀ p ∈ K, 0 ≤ p.1) (hn' : (basePlane K).Nonempty)
    (hr : adim (basePlane K) + 1 = adim K) :
    (∃ a ∈ S, ∀ y ∈ T, (e.symm (a,y)).1 = 0) ∨
    (∃ b ∈ T, ∀ x ∈ S, (e.symm (x,b)).1 = 0) := by
  obtain ⟨p,hp⟩ := hn'
  obtain ⟨a,b,he⟩ : ∃ a b, e.symm (a,b) = p :=
    ⟨(e p).1,(e p).2,e.symm_apply_apply p⟩
  subst p
  obtain ⟨ha,hb⟩ := (inprod e h _ _).mp hp.1
  by_cases he : ∀ x ∈ S, (e.symm (x,b)).1 = 0
  · exact Or.inr ⟨b,hb,he⟩
  push Not at he
  obtain ⟨x,hx,hx'⟩ := he
  let g : ℝ × E →ᵃ[ℝ] ℝ := AffineMap.fst.comp
    (e.symm.toAffineMap.comp ((AffineMap.const ℝ (ℝ × E) a).prod
      (AffineMap.snd.comp e.toAffineMap)))
  have ge (u v) : g (e.symm (u,v)) = (e.symm (a,v)).1 := by
    change (e.symm (a,(e (e.symm (u,v))).2)).1 = _
    rw [e.apply_symm_apply]
  have hz : ∀ p ∈ basePlane K, g p = 0 := by
    intro p hp'
    obtain ⟨u,v,he⟩ : ∃ u v, e.symm (u,v) = p :=
      ⟨(e p).1,(e p).2,e.symm_apply_apply p⟩
    subst p
    obtain ⟨hu,hv⟩ := (inprod e h _ _).mp hp'.1
    rw [ge]
    linarith [hp'.2,hp.2,rectangle e u a v b,
      hn _ ((inprod e h _ _).mpr ⟨hu,hb⟩),hn _ ((inprod e h _ _).mpr ⟨ha,hv⟩)]
  have hc := vanishes hr hp ((inprod e h _ _).mpr ⟨hx,hb⟩) hx'
    g hz ((ge x b).trans hp.2)
  exact Or.inl ⟨a,ha,fun y hy => (ge a y).symm.trans
    (hc _ ((inprod e h _ _).mpr ⟨ha,hy⟩))⟩

private def regroup (F : Type*) [AddCommGroup F] [Module ℝ F]
    (e : ℝ × E ≃ᵃ[ℝ] X × Y) : ℝ × E × F ≃ᵃ[ℝ] (X × F) × Y :=
  (AffineEquiv.prodAssoc ℝ ℝ E F).symm.trans
    ((e.prodCongr (AffineEquiv.refl ℝ F)).trans
      ((AffineEquiv.prodAssoc ℝ X Y F).trans
        (((AffineEquiv.refl ℝ X).prodCongr (AffineEquiv.prodComm ℝ Y F)).trans
          (AffineEquiv.prodAssoc ℝ X F Y).symm)))

theorem split_right (e : ℝ × E ≃ᵃ[ℝ] X × Y) (h : e '' K = S ×ˢ T)
    (hk : mixed K) (hr : mixed R)
    {a : X} (hz : ∀ y ∈ T, (e.symm (a,y)).1 = 0) :
    ∃ Z : Set (X × F), Z.Nontrivial ∧
      ∃ f : ℝ × E × F ≃ᵃ[ℝ] (X × F) × Y, f '' sync K R = Z ×ˢ T := by
  obtain ⟨u,hu⟩ := hk.1
  obtain ⟨v,hv⟩ := hk.2
  obtain ⟨c,hc⟩ := hr.1
  obtain ⟨d,hd⟩ := hr.2
  have hk' (p : ℝ × E) (hp : p ∈ K) : (e p).1 ∈ S ∧ (e p).2 ∈ T := by
    have he := mem_image_of_mem e hp
    rwa [h] at he
  let b := (e (0,u)).2
  have hb : b ∈ T := (hk' (0,u) hu).2
  let t (x : X) := (e.symm (x,b)).1
  have ht (x : X) (y : Y) (hy : y ∈ T) : t x = (e.symm (x,y)).1 := by
    unfold t
    linarith [rectangle e x a y b,hz y hy,hz b hb]
  have htt (p : ℝ × E) (hp : p ∈ K) : t (e p).1 = p.1 := by
    rw [ht _ _ (hk' p hp).2]
    exact congrArg Prod.fst (e.symm_apply_apply p)
  let Z : Set (X × F) := {z | z.1 ∈ S ∧ (t z.1,z.2) ∈ R}
  have nz : Z.Nontrivial := by
    refine ⟨((e (0,u)).1,c),⟨(hk' _ hu).1,?_⟩,
      ((e (1,v)).1,d),⟨(hk' _ hv).1,?_⟩,?_⟩
    · change (t (e (0,u)).1,c) ∈ R
      rw [htt (0,u) hu]
      exact hc
    · change (t (e (1,v)).1,d) ∈ R
      rw [htt (1,v) hv]
      exact hd
    · intro he
      have he' := congrArg (fun p : X × F => t p.1) he
      exact zero_ne_one ((htt (0,u) hu).symm.trans (he'.trans (htt (1,v) hv)))
  refine ⟨Z,nz,regroup F e,?_⟩
  ext ⟨⟨x,w⟩,y⟩
  constructor
  · rintro ⟨⟨s,j,z⟩,⟨hp,hq⟩,he⟩
    change (((e (s,j)).1,z),(e (s,j)).2) = ((x,w),y) at he
    rw [← he]
    exact ⟨⟨(hk' _ hp).1,by
      change (t (e (s,j)).1,z) ∈ R
      rw [htt _ hp]
      exact hq⟩,(hk' _ hp).2⟩
  · rintro ⟨⟨hx,hw⟩,hy⟩
    refine ⟨((e.symm (x,y)).1,(e.symm (x,y)).2,w),
      ⟨(inprod e h x y).mpr ⟨hx,hy⟩,?_⟩,?_⟩
    · change (t x,w) ∈ R at hw
      rw [ht x y hy] at hw
      exact hw
    · change (((e (e.symm (x,y))).1,w),(e (e.symm (x,y))).2) = _
      rw [e.apply_symm_apply]

/-- A nontrivial splitting of either constituent gives a nontrivial
splitting of the full synchronized body. Apply after swapping blocks
to handle a splitting in the second constituent. -/
theorem split_sync [FiniteDimensional ℝ E]
    (e : ℝ × E ≃ᵃ[ℝ] X × Y) (h : e '' K = S ×ˢ T)
    (ns : S.Nontrivial) (nt : T.Nontrivial)
    (hn : ∀ p ∈ K, 0 ≤ p.1)
    (hd : adim (basePlane K) + 1 = adim K)
    (hk : mixed K) (hr : mixed R) :
    (∃ Z : Set (X × F), Z.Nontrivial ∧ T.Nontrivial ∧
      ∃ f : ℝ × E × F ≃ᵃ[ℝ] (X × F) × Y, f '' sync K R = Z ×ˢ T) ∨
    (∃ Z : Set (Y × F), Z.Nontrivial ∧ S.Nontrivial ∧
      ∃ f : ℝ × E × F ≃ᵃ[ℝ] (Y × F) × X, f '' sync K R = Z ×ˢ S) := by
  obtain ⟨u,hu⟩ := hk.1
  rcases base_factor e h hn ⟨(0,u),hu,rfl⟩ hd with ⟨a,_,hz⟩|⟨b,_,hz⟩
  · obtain ⟨Z,hZ,hf⟩ := split_right e h hk hr hz
    exact .inl ⟨Z,hZ,nt,hf⟩
  let e' := e.trans (AffineEquiv.prodComm ℝ X Y)
  have h' : e' '' K = T ×ˢ S := by
    ext ⟨y,x⟩
    constructor
    · rintro ⟨p,hp,he⟩
      have he' : e p ∈ S ×ˢ T := h ▸ mem_image_of_mem e hp
      rw [← he]
      exact ⟨he'.2,he'.1⟩
    · rintro ⟨hy,hx⟩
      exact ⟨e.symm (x,y),(inprod e h _ _).mpr ⟨hx,hy⟩,
        congrArg (AffineEquiv.prodComm ℝ X Y) (e.apply_symm_apply (x,y))⟩
  obtain ⟨Z,hZ,hf⟩ := split_right e' h' hk hr (a := b) hz
  exact .inr ⟨Z,hZ,ns,hf⟩

#print axioms base_factor
#print axioms split_right
#print axioms split_sync
end WinterSlices
