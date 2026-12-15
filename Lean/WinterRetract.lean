import WinterRectangle

/-!
An affine retraction principle for effect extension.
The two projections of a synchronized product are split by interpolating
between any two endpoint points of the other factor. No generic choices
of supporting functionals, or nondegeneracy of the top layer, are needed.
-/

noncomputable section
open Set Module

namespace Winter
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Set E} {K : Set F}

private theorem compose_value {u : F → ℝ} (hu : u ∈ affineSpace F) (r : E →ᵃ[ℝ] F) :
    u ∘ r ∈ affineSpace E := by
  obtain ⟨l,c,hl⟩ := hu
  refine ⟨l.comp r.linear,l (r 0) + c,?_⟩
  intro x
  have hx : r x = r.linear x + r 0 := by
    simpa using (show r (x+0) = r.linear x + r 0 from r.map_vadd 0 x)
  simp only [Function.comp_apply,hl,hx,map_add,LinearMap.comp_apply,add_assoc]

/-- Only the retraction needs to be continuous, in order to pull back
continuous exposing objectives. No convexity or compactness is required. -/
theorem ExtendsEffects.retract (he : ExtendsEffects P) (r : E →ᵃ[ℝ] F)
    (s : F →ᵃ[ℝ] E) (hr : Continuous r.linear)
    (hrP : MapsTo r P K) (hsK : MapsTo s K P) (hid : ∀ x ∈ K, r (s x) = x) :
    ExtendsEffects K := by
  intro G inst hg u hu
  obtain ⟨p⟩ := inst
  let H := P ∩ r ⁻¹' G
  have hpre (y : G) : s y ∈ H :=
    ⟨hsK (hg.subset y.property),show r (s y) ∈ G by
      rw [hid y (hg.subset y.property)]; exact y.property⟩
  have hn : H.Nonempty := ⟨_,hpre p⟩
  have hH : IsExposed ℝ P H := by
    obtain ⟨l,hl⟩ := hg ⟨p,p.property⟩
    let f : E →L[ℝ] ℝ := l.comp ⟨r.linear,hr⟩
    have hf (x) : l (r x) = f x + l (r 0) := by
      have hx : r x = r.linear x + r 0 := by
        simpa using (show r (x+0) = r.linear x + r 0 from r.map_vadd 0 x)
      rw [hx,map_add]
      rfl
    intro _
    refine ⟨f,?_⟩
    ext x
    change (x ∈ P ∧ r x ∈ G) ↔ _
    rw [hl]
    constructor
    · rintro ⟨hx,_,hb⟩
      refine ⟨hx,?_⟩
      intro y hy
      have hh := hb (r y) (hrP hy)
      rw [hf y,hf x] at hh
      exact le_of_add_le_add_right hh
    rintro ⟨hx,hb⟩
    refine ⟨hx,hrP hx,?_⟩
    intro y hy
    have hh := hb (s y) (hsK hy)
    rw [← hid y hy,hf (s y),hf x]
    exact add_le_add_left hh _
  let _ : Nonempty G := ⟨p⟩
  obtain ⟨v,hv,hv'⟩ := to_ambient u
  obtain ⟨w,hw,hw',hb⟩ := he.ambient hH hn (compose_value hv r) (by
    intro x hx
    have hgx : r x ∈ G := hx.2
    change v (r x) ∈ Icc (0:ℝ) 1
    rw [show v (r x) = u ⟨r x,mem_affineSpan ℝ hgx⟩ from hv' ⟨_,mem_affineSpan ℝ hgx⟩]
    exact hu ⟨_,hgx⟩)
  refine ⟨_,compose_value hw s,?_,fun _ hx => hb _ (hsK hx)⟩
  intro x
  change w (s x) = _
  rw [hw' _ (hpre x),Function.comp_apply,hid x (hg.subset x.property)]
  exact hv' ⟨x,mem_affineSpan ℝ x.property⟩

#print axioms ExtendsEffects.retract

end Winter

namespace WinterSlices
open Winter
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Set (ℝ × E)} {T : Set (ℝ × F)}

private def edge (a b : F) : ℝ →ᵃ[ℝ] F where
  toFun t := a + t • (b-a)
  linear := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (b-a)
  map_vadd' t v := by
    change a + (v+t) • (b-a) = v • (b-a) + (a + t • (b-a))
    rw [add_smul]
    abel

theorem Layered.section_map (ht : Layered T) :
    ∃ g : ℝ →ᵃ[ℝ] F, ∀ t ∈ Icc (0:ℝ) 1, (t,g t) ∈ T := by
  obtain ⟨a,ha⟩ := ht.both.1
  obtain ⟨b,hb⟩ := ht.both.2
  refine ⟨edge a b,?_⟩
  intro t h
  have he : (t,edge a b t) = (1-t) • ((0:ℝ),a) + t • ((1:ℝ),b) := by
    apply Prod.ext
    · simp
    change a + t • (b-a) = (1-t) • a + t • b
    module
  rw [he]
  exact ht.convex ha hb (sub_nonneg.mpr h.2) h.1 (by ring)

theorem sync_extends_left (he : ExtendsEffects (sync K T))
    (hk : Layered K) (ht : Layered T) : ExtendsEffects K := by
  obtain ⟨g,hg⟩ := ht.section_map
  let r : ℝ × E × F →ᵃ[ℝ] ℝ × E := AffineMap.fst.prod (AffineMap.fst.comp AffineMap.snd)
  let s : ℝ × E →ᵃ[ℝ] ℝ × E × F :=
    AffineMap.fst.prod (AffineMap.snd.prod (g.comp AffineMap.fst))
  refine he.retract r s (continuous_fst.prodMk continuous_snd.fst)
    (fun _ hp => hp.1) ?_ (fun _ _ => rfl)
  rintro ⟨t,x⟩ hx
  exact ⟨hx,hg t (hk.decompose hx).1⟩

theorem sync_extends_right (he : ExtendsEffects (sync K T))
    (hk : Layered K) (ht : Layered T) : ExtendsEffects T := by
  obtain ⟨g,hg⟩ := hk.section_map
  let r : ℝ × E × F →ᵃ[ℝ] ℝ × F := AffineMap.fst.prod (AffineMap.snd.comp AffineMap.snd)
  let s : ℝ × F →ᵃ[ℝ] ℝ × E × F :=
    AffineMap.fst.prod ((g.comp AffineMap.fst).prod AffineMap.snd)
  refine he.retract r s (continuous_fst.prodMk continuous_snd.snd)
    (fun _ hp => hp.2) ?_ (fun _ _ => rfl)
  rintro ⟨t,x⟩ hx
  exact ⟨hg t (ht.decompose hx).1,hx⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Both factors of an actual rectangle decomposition inherit the full
effect extension property. -/
theorem rectangle_extends {U : Set E} {V : Set F} {S : Finset (ℝ × E × F)}
    (he : ExtendsEffects (convexHull ℝ (S : Set (ℝ × E × F))))
    (hu : U.Nonempty) (hv : V.Nonempty)
    (hU : vectorSpan ℝ U = ⊤) (hV : vectorSpan ℝ V = ⊤)
    (hr : ∀ x ∈ U, ∀ y ∈ V, ((0:ℝ),x,y) ∈ vertices S)
    (h0 : ∀ p ∈ vertices S, 0 ≤ p.1)
    (h1 : ∃ p ∈ vertices S, p.1 = 1) :
    let P := convexHull ℝ (S : Set (ℝ × E × F))
    ExtendsEffects (projL P) ∧ ExtendsEffects (projR P) := by
  intro P
  have hs : P = sync (projL P) (projR P) := rectangle_sync he hu hv hU hV hr
  obtain ⟨hK,hT⟩ := (rectangle_layered he hu hv hU hV hr h0 h1).projections
  change ExtendsEffects P at he
  rw [hs] at he
  exact ⟨sync_extends_left he hK hT,sync_extends_right he hK hT⟩

#print axioms sync_extends_left
#print axioms rectangle_extends
theorem full_rank_of_bottom {U : Set E}
    (hk : mixed K) (hu : U.Nonempty) (hU : vectorSpan ℝ U = ⊤)
    (h : U ⊆ cut K 0) : adim K = finrank ℝ E + 1 := by
  let B := ({0} : Set ℝ) ×ˢ U
  have hb : B ⊆ K := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    exact h hx
  have hr : adim B = finrank ℝ E := by
    rw [adim_prod (singleton_nonempty 0) hu]
    unfold adim
    rw [vectorSpan_singleton,hU]
    simp
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hk.2
  have hv : vectorSpan ℝ B < vectorSpan ℝ K := by
    refine ⟨vectorSpan_mono ℝ hb,?_⟩
    intro hle
    have hn : ((1:ℝ),y)-(0,x) ∈ vectorSpan ℝ B :=
      hle (vsub_mem_vectorSpan ℝ hy (h hx))
    unfold B at hn
    rw [vectorSpan_prod_eq (singleton_nonempty 0) ⟨x,hx⟩,vectorSpan_singleton] at hn
    simp [Submodule.mem_prod] at hn
  have hl : adim B < adim K := Submodule.finrank_lt_finrank_of_lt hv
  have hh : adim K ≤ finrank ℝ (ℝ × E) := Submodule.finrank_le _
  rw [finrank_prod,Module.finrank_self] at hh
  omega

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem projections_hulls (S : Finset (ℝ × E × F)) :
    let P := convexHull ℝ (S : Set (ℝ × E × F))
    (∃ R : Finset (ℝ × E), projL P = convexHull ℝ (R : Set (ℝ × E))) ∧
    (∃ T : Finset (ℝ × F), projR P = convexHull ℝ (T : Set (ℝ × F))) := by
  classical
  intro P
  let r : ℝ × E × F →ₗ[ℝ] ℝ × E := LinearMap.fst ℝ ℝ (E × F) |>.prod
    ((LinearMap.fst ℝ E F).comp (LinearMap.snd ℝ ℝ (E × F)))
  let s : ℝ × E × F →ₗ[ℝ] ℝ × F := LinearMap.fst ℝ ℝ (E × F) |>.prod
    ((LinearMap.snd ℝ E F).comp (LinearMap.snd ℝ ℝ (E × F)))
  constructor
  · refine ⟨S.image r,?_⟩
    rw [Finset.coe_image,← LinearMap.image_convexHull]
    ext ⟨t,x⟩
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨(t,x,y),hy,rfl⟩
    rintro ⟨⟨u,a,b⟩,h,hp⟩
    change (u,a) = (t,x) at hp
    cases hp
    exact ⟨b,h⟩
  · refine ⟨S.image s,?_⟩
    rw [Finset.coe_image,← LinearMap.image_convexHull]
    ext ⟨t,y⟩
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(t,x,y),hx,rfl⟩
    rintro ⟨⟨u,a,b⟩,h,hp⟩
    change (u,b) = (t,y) at hp
    cases hp
    exact ⟨a,h⟩

/-- The exact recursive input for a dimension induction. Unlike a claim
about projections of general polytopes, this needs the rectangle. -/
theorem rectangle_descent [Nontrivial E] [Nontrivial F]
    {U : Set E} {V : Set F} {S : Finset (ℝ × E × F)}
    (he : ExtendsEffects (convexHull ℝ (S : Set (ℝ × E × F))))
    (hu : U.Nonempty) (hv : V.Nonempty)
    (hU : vectorSpan ℝ U = ⊤) (hV : vectorSpan ℝ V = ⊤)
    (hr : ∀ x ∈ U, ∀ y ∈ V, ((0:ℝ),x,y) ∈ vertices S)
    (h0 : ∀ p ∈ vertices S, 0 ≤ p.1)
    (h1 : ∃ p ∈ vertices S, p.1 = 1) :
    let P := convexHull ℝ (S : Set (ℝ × E × F))
    ∃ R : Finset (ℝ × E), ∃ T : Finset (ℝ × F),
      projL P = convexHull ℝ (R : Set (ℝ × E)) ∧
      projR P = convexHull ℝ (T : Set (ℝ × F)) ∧
      P = sync (projL P) (projR P) ∧
      Layered (projL P) ∧ Layered (projR P) ∧
      ExtendsEffects (projL P) ∧ ExtendsEffects (projR P) ∧
      adim (projL P) < adim P ∧ adim (projR P) < adim P := by
  intro P
  have hs : P = sync (projL P) (projR P) := rectangle_sync he hu hv hU hV hr
  obtain ⟨⟨R,hR⟩,⟨T,hT⟩⟩ := projections_hulls S
  obtain ⟨hK,hW⟩ := (rectangle_layered he hu hv hU hV hr h0 h1).projections
  obtain ⟨heK,heW⟩ := rectangle_extends he hu hv hU hV hr h0 h1
  refine ⟨R,T,hR,hT,hs,hK,hW,heK,heW,?_⟩
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  have hl : adim (projL P) = finrank ℝ E + 1 :=
    full_rank_of_bottom hK.both ⟨x,hx⟩ hU
      (fun z hz => ⟨y,(mem_vertices.mp (hr z hz y hy)).1⟩)
  have hh : adim (projR P) = finrank ℝ F + 1 :=
    full_rank_of_bottom hW.both ⟨y,hy⟩ hV
      (fun z hz => ⟨x,(mem_vertices.mp (hr x hx z hz)).1⟩)
  have hd : adim P + 1 = adim (projL P) + adim (projR P) := by
    exact (congrArg (fun X => adim X + 1) hs).trans
      (adim_sync hK.convex hW.convex hK.both hW.both)
  have hx : 0 < finrank ℝ E := finrank_pos
  have hy : 0 < finrank ℝ F := finrank_pos
  omega

#print axioms rectangle_descent

end WinterSlices

