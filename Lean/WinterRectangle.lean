import WinterMixed
import WinterPyramids

/-!
Affine effect extension gives an actual binary halfspace presentation in
the original vector space. A rectangle of vertices spanning a single
horizontal hyperplane then gives the full product over the height.
-/

noncomputable section
open scoped Classical
open Set Module Winter
namespace WinterSlices

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

/-- Binary tests describe the whole body in the original ambient space.
This includes lower-dimensional bodies and redundant generators. -/
theorem binary_complete {S : Finset D}
    (he : ExtendsEffects (convexHull ℝ (S : Set D))) (z : D) :
    z ∈ convexHull ℝ (S : Set D) ↔
    ∀ u ∈ affineSpace D, (∀ p ∈ vertices S, u p = 0 ∨ u p = 1) → 0 ≤ u z := by
  constructor
  · intro hz u hu hb
    rw [← vertices_hull S] at hz
    refine ((effect_on_hull (S:=vertices S) hu).mp ?_ z hz).1
    intro p hp
    rcases hb p hp with h|h <;> simp [h]
  intro h
  let A := polytope S
  let P := A.P
  have hz (u : D → ℝ) (hu : u ∈ A.V) (h0 : ∀ p ∈ P, u p = 0) : u z = 0 := by
    have h1 := h u hu (fun p hp => Or.inl (h0 p hp))
    have h2 := h (-u) (A.V.neg_mem hu) (fun p hp => Or.inl (by simp [h0 p hp]))
    exact le_antisymm (neg_nonneg.mp h2) h1
  by_contra hn
  obtain ⟨g,c,hl,hg⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (S.finite_toSet.isCompact_convexHull ℝ).isClosed hn
  let u := fun x => g x - c
  have hu : u ∈ A.V := ⟨g.toLinearMap,-c,by simp [u,sub_eq_add_neg]⟩
  have hp (p : D) (h : p ∈ P) : 0 ≤ u p :=
    (sub_pos.mpr (hg p (mem_vertices.mp h).1)).le
  have hneg : u z < 0 := sub_neg.mpr hl
  by_cases hcard : 1 < P.card
  · obtain ⟨l,hl⟩ := LinearMap.exists_rightInverse_of_surjective
      (A.restriction P).rangeRestrict (A.restriction P).range_rangeRestrict
    let φ : StrongDual ℝ (A.Space P) :=
      (((LinearMap.proj (R := ℝ) (φ := fun _ : D => ℝ) z).comp A.V.subtype).comp
        l).toContinuousLinearMap
    have test (v : D → ℝ) (hv : v ∈ A.V) : φ (A.rep P v hv) = v z := by
      let w := A.rep P v hv
      have h0 := LinearMap.congr_fun hl w
      have hw : ∀ p ∈ P, ((l w).val - v) p = 0 := by
        intro p hp
        exact sub_eq_zero.mpr (congrArg (fun a : A.Space P => a.val ⟨p,hp⟩) h0)
      exact sub_eq_zero.mp (hz _ (A.V.sub_mem (l w).property hv) hw)
    apply hneg.not_ge
    rw [← test u hu]
    refine Cloud.positive_eval Cloud.Reached.root hcard φ ?_ _ ?_
    · intro F hF
      rw [Cloud.axis_eq hF]
      change 0 ≤ φ (A.rep P (A.slack F P) (A.sl hF).1)
      rw [test]
      obtain ⟨m,hm,hm'⟩ := Cloud.two_levels ((cover_iff_extendsEffects S).mpr he)
        Cloud.Reached.root hF
      have hb (p) (hp : p ∈ P) :
          (m⁻¹ • A.slack F P) p = 0 ∨ (m⁻¹ • A.slack F P) p = 1 := by
        by_cases hf : p ∈ F
        · exact Or.inl (by simp [show A.slack F P p = 0 from (A.sl hF).2.1 p hf])
        exact Or.inr (by simp [show A.slack F P p = m from hm' p hp hf,inv_mul_cancel₀ hm.ne'])
      have hmz : 0 ≤ m⁻¹ * A.slack F P z :=
        h _ (A.V.smul_mem _ (A.sl hF).1) hb
      exact nonneg_of_mul_nonneg_right hmz (inv_pos.mpr hm)
    · intro i hi
      rw [Cloud.ev_apply,Cloud.at_rep hi]
      exact hp i hi
  by_cases hP : P.Nonempty
  · obtain ⟨p,hp'⟩ := hP
    have hc : ∀ q ∈ P, (u - u p • (1 : D → ℝ)) q = 0 := by
      intro q hq
      have hqp : q = p := Finset.card_le_one.mp (not_lt.mp hcard) q hq p hp'
      simp [hqp]
    have heq := hz _ (A.V.sub_mem hu (A.V.smul_mem _ A.unit)) hc
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at heq
    linarith [hp p hp']
  have h0 := hz _ A.unit (fun p hp => (hP ⟨p,hp⟩).elim)
  exact one_ne_zero h0

#print axioms binary_complete

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {U : Set E} {V : Set F} {S : Finset (ℝ × E × F)}

/-- No assumed inequality description. It suffices that the vertices contain
a single rectangle whose two factors both affinely span. -/
theorem rectangle_sync
    (he : ExtendsEffects (convexHull ℝ (S : Set (ℝ × E × F))))
    (hu : U.Nonempty) (hv : V.Nonempty)
    (hU : vectorSpan ℝ U = ⊤) (hV : vectorSpan ℝ V = ⊤)
    (hr : ∀ x ∈ U, ∀ y ∈ V, ((0:ℝ),x,y) ∈ vertices S) :
    let P := convexHull ℝ (S : Set (ℝ × E × F))
    P = sync (projL P) (projR P) := by
  let I := {p : ((ℝ × E × F) →ₗ[ℝ] ℝ) × ℝ //
    ∀ z ∈ vertices S, p.1 z + p.2 = 0 ∨ p.1 z + p.2 = 1}
  let g (i : I) := i.val.1
  let c (i : I) := i.val.2
  refine binary_sync hu hv hU hV g c ?_ (fun i x hx y hy => i.property _ (hr x hx y hy))
  intro z
  rw [binary_complete he]
  constructor
  · intro h i
    exact h (fun p => g i p + c i) ⟨g i,c i,fun _ => rfl⟩ i.property
  rintro h u ⟨l,k,hl⟩ hb
  rw [hl]
  exact h ⟨(l,k),fun p hp => by simpa only [hl] using hb p hp⟩

#print axioms rectangle_sync
/- An affine function vanishing on a spanning rectangle is a multiple
of the height coordinate. -/
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem multiple_height
    (hu : U.Nonempty) (hv : V.Nonempty)
    (hU : vectorSpan ℝ U = ⊤) (hV : vectorSpan ℝ V = ⊤)
    {u : ℝ × E × F → ℝ} (hf : u ∈ affineSpace (ℝ × E × F))
    (hz : ∀ x ∈ U, ∀ y ∈ V, u (0,x,y) = 0) :
    ∃ a : ℝ, ∀ z, u z = a*z.1 := by
  obtain ⟨g,k,hg⟩ := hf
  let l := g.comp (LinearMap.inr ℝ ℝ (E × F))
  have h0 (p) (hp : p ∈ U ×ˢ V) : l p + k = 0 :=
    (hg _).symm.trans (hz _ hp.1 _ hp.2)
  obtain ⟨p,hp⟩ := hu.prod hv
  have hl : vectorSpan ℝ (U ×ˢ V) ≤ LinearMap.ker l := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp,Submodule.span_le]
    rintro _ ⟨q,hq,rfl⟩
    change l (q-p) = 0
    rw [map_sub]
    linarith [h0 q hq,h0 p hp]
  rw [vectorSpan_prod_eq hu hv,hU,hV,Submodule.prod_top] at hl
  have hall (q) : l q = 0 := hl Submodule.mem_top
  have hk : k = 0 := by linarith [h0 p hp,hall p]
  refine ⟨g (1,0,0),?_⟩
  rintro ⟨t,q⟩
  rw [hg,hk,add_zero,mul_comm]
  have he : (t,q) = t • ((1:ℝ),0,0) + (0,q) := by simp
  change g (t,q) = t * g (1,0,0)
  rw [he,map_add,map_smul,show g (0,q) = 0 from hall q,add_zero,smul_eq_mul]

/-- Normalizing the height by one vertex off the rectangle is enough.
No top support, facet or two-level assumption is needed. -/
theorem rectangle_levels
    (he : ExtendsEffects (convexHull ℝ (S : Set (ℝ × E × F))))
    (hu : U.Nonempty) (hv : V.Nonempty)
    (hU : vectorSpan ℝ U = ⊤) (hV : vectorSpan ℝ V = ⊤)
    (hr : ∀ x ∈ U, ∀ y ∈ V, ((0:ℝ),x,y) ∈ vertices S)
    (h0 : ∀ p ∈ vertices S, 0 ≤ p.1)
    (h1 : ∃ p ∈ vertices S, p.1 = 1) :
    ∀ p ∈ vertices S, p.1 = 0 ∨ p.1 = 1 := by
  let A := polytope S
  let l := LinearMap.fst ℝ ℝ (E × F)
  have hl : (fun z => l z) ∈ A.V := ⟨l,0,by simp⟩
  obtain ⟨p,hp,hp1⟩ := h1
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  have hz := A.zeros hl (E:=A.P) h0 (hr x hx y hy) rfl
  have hnp : p ∉ A.P.filter (fun z => l z = 0) := by
    intro hh
    have hz : p.1 = 0 := (Finset.mem_filter.mp hh).2
    linarith
  obtain ⟨G,hG,hs⟩ := A.over hz ⟨hz.1,fun h => hnp (h hp)⟩
  obtain ⟨a,ha⟩ := multiple_height (U:=U) (V:=V) ⟨x,hx⟩ ⟨y,hy⟩ hU hV (A.sl hG).1
    (fun x hx y hy => (A.sl hG).2.1 _ (hs (Finset.mem_filter.mpr ⟨hr x hx y hy,rfl⟩)))
  obtain ⟨m,hm,hm'⟩ := Cloud.two_levels ((cover_iff_extendsEffects S).mpr he)
    Cloud.Reached.root hG
  have ha0 : a ≠ 0 := by
    obtain ⟨q,hq,hq'⟩ := Finset.not_subset.mp hG.2.1.2
    intro h
    have hh := ha q
    rw [h,zero_mul] at hh
    exact ((A.sl hG).2.2 _ hq hq').ne' hh
  have hbit (q) (hq : q ∈ vertices S) : q.1 = 0 ∨ a*q.1 = m := by
    by_cases h : q ∈ G
    · exact Or.inl ((mul_eq_zero.mp ((ha q).symm.trans ((A.sl hG).2.1 q h))).resolve_left ha0)
    exact Or.inr ((ha q).symm.trans (hm' q hq h))
  have heq : a = m := by
    simpa [hp1] using hbit p hp
  intro q hq
  rcases hbit q hq with h|h
  · exact Or.inl h
  exact Or.inr (mul_left_cancel₀ ha0 (by rw [h,heq,mul_one]))

#print axioms rectangle_levels

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Layered.image {K : Set (ℝ × E)} (hk : Layered K) (g : E →L[ℝ] F) :
    Layered (((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap g.toLinearMap) '' K) := by
  let f := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap g.toLinearMap
  have hf : Continuous f := continuous_fst.prodMk (g.continuous.comp continuous_snd)
  obtain ⟨a,ha⟩ := hk.both.1
  obtain ⟨b,hb⟩ := hk.both.2
  change Layered (f '' K)
  refine ⟨hk.compact.image hf,hk.convex.linear_image f,
    ⟨⟨g a,(0,a),ha,rfl⟩,⟨g b,(1,b),hb,rfl⟩⟩,?_⟩
  refine (image_mono (f:=f) hk.generate).trans ?_
  unfold layers
  rw [LinearMap.image_convexHull]
  apply convexHull_mono
  rintro _ ⟨⟨t,x⟩,(⟨ht,hx⟩|⟨ht,hx⟩),rfl⟩
  · change t = 0 at ht
    subst t
    exact Or.inl ⟨rfl,(0,x),hx,rfl⟩
  · change t = 1 at ht
    subst t
    exact Or.inr ⟨rfl,(1,x),hx,rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Layered.projections {P : Set (ℝ × E × F)} (hk : Layered P) :
    Layered (projL P) ∧ Layered (projR P) := by
  have hL := hk.image (ContinuousLinearMap.fst ℝ E F)
  have hR := hk.image (ContinuousLinearMap.snd ℝ E F)
  constructor
  · convert hL using 1
    ext ⟨t,x⟩
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨(t,x,y),hy,rfl⟩
    rintro ⟨⟨r,a,b⟩,h,hp⟩
    change (r,a) = (t,x) at hp
    cases hp
    exact ⟨b,h⟩
  · convert hR using 1
    ext ⟨t,y⟩
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(t,x,y),hx,rfl⟩
    rintro ⟨⟨r,a,b⟩,h,hp⟩
    change (r,b) = (t,y) at hp
    cases hp
    exact ⟨a,h⟩

theorem rectangle_layered
    (he : ExtendsEffects (convexHull ℝ (S : Set (ℝ × E × F))))
    (hu : U.Nonempty) (hv : V.Nonempty)
    (hU : vectorSpan ℝ U = ⊤) (hV : vectorSpan ℝ V = ⊤)
    (hr : ∀ x ∈ U, ∀ y ∈ V, ((0:ℝ),x,y) ∈ vertices S)
    (h0 : ∀ p ∈ vertices S, 0 ≤ p.1)
    (h1 : ∃ p ∈ vertices S, p.1 = 1) :
    Layered (convexHull ℝ (S : Set (ℝ × E × F))) := by
  rw [← vertices_hull S]
  apply layered_hull _ (rectangle_levels he hu hv hU hV hr h0 h1)
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  obtain ⟨⟨t,p⟩,hp,hp1⟩ := h1
  change t = 1 at hp1
  subst t
  exact ⟨⟨(x,y),subset_convexHull ℝ _ (hr x hx y hy)⟩,⟨p,subset_convexHull ℝ _ hp⟩⟩

/-- From one supporting rectangle all the way to the hereditary obstruction
in an arbitrary mixed exposed face of the left factor. -/
theorem rectangle_mixed_bound
    (he : ExtendsEffects (convexHull ℝ (S : Set (ℝ × E × F))))
    (hu : U.Nonempty) (hv : V.Nonempty)
    (hU : vectorSpan ℝ U = ⊤) (hV : vectorSpan ℝ V = ⊤)
    (hr : ∀ x ∈ U, ∀ y ∈ V, ((0:ℝ),x,y) ∈ vertices S)
    (h0 : ∀ p ∈ vertices S, 0 ≤ p.1)
    (h1 : ∃ p ∈ vertices S, p.1 = 1) :
    let P := convexHull ℝ (S : Set (ℝ × E × F))
    ∀ {Q L : Set (ℝ × E)}, IsExposed ℝ (projL P) Q → mixed Q → facet Q L → mixed L →
      ∀ v : F →L[ℝ] ℝ, width (cut (projR P) 1) v < width (cut (projR P) 0) v →
      adim (cut Q 0) ≤ adim (cut L 0) + 1 := by
  intro P Q L hq hmq hf hl v hw
  have hs : P = sync (projL P) (projR P) := rectangle_sync he hu hv hU hV hr
  obtain ⟨hK,hT⟩ := (rectangle_layered he hu hv hU hV hr h0 h1).projections
  have hex : IsExposed ℝ P (sync (projL P) (projR P)) := by rw [← hs]
  exact mixed_face_bound he hex hK hT hq hmq hf hl v hw

#print axioms rectangle_layered
#print axioms rectangle_mixed_bound

end WinterSlices


