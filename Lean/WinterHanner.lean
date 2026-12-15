import WinterFaces

/-!
The Hanner recursion preserves the extension property. A stronger invariant
is used throughout the construction. Every affine function bounded by r on
a proper exposed face has a linear extension bounded by r on the body.
All summands are embedded in the same space, with independent spans.
-/
noncomputable section
open scoped Classical Pointwise
open Set
namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The origin is allowed as a zero-dimensional base. Minkowski addition
in independent subspaces realizes the Cartesian product. -/
inductive Hanner : Set E → Prop where
  | point : Hanner {0}
  | segment (x : E) : Hanner (convexHull ℝ ({x,-x} : Set E))
  | product {P Q : Set E} : Hanner P → Hanner Q →
      Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q) → Hanner (P + Q)
  | free {P Q : Set E} : Hanner P → Hanner Q →
      Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q) → Hanner (convexHull ℝ (P ∪ Q))

namespace Hanner
variable {P Q F G : Set E}

/-- Simultaneous linear interpolation on two independent summands. -/
theorem glue (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q))
    (a b : E →ₗ[ℝ] ℝ) :
    ∃ v : E →ₗ[ℝ] ℝ, (∀ x ∈ P, v x = a x) ∧ ∀ y ∈ Q, v y = b y := by
  let A := Submodule.span ℝ P
  let B := Submodule.span ℝ Q
  let t := A.subtype.coprod B.subtype
  have ht : LinearMap.ker t = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x,y⟩ h
    change (x : E) + (y : E) = 0 at h
    have hz := eq_neg_of_add_eq_zero_left h
    have hx : (x : E) = 0 :=
      Submodule.disjoint_def.mp hd x x.property (hz.symm ▸ B.neg_mem y.property)
    have hy : (y : E) = 0 := by simpa [hx] using h
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  obtain ⟨w,hw⟩ := t.exists_leftInverse_of_injective ht
  let l := (a.comp A.subtype).coprod (b.comp B.subtype)
  have he (x : A) (y : B) : (l.comp w) ((x : E) + (y : E)) = a x + b y := by
    change l ((w.comp t) (x,y)) = _
    rw [hw]
    rfl
  refine ⟨l.comp w,?_,?_⟩
  · exact fun x hx => by simpa using he ⟨x,Submodule.subset_span hx⟩ 0
  exact fun y hy => by simpa using he 0 ⟨y,Submodule.subset_span hy⟩

def LinearExtension (K : Set E) : Prop :=
  ∀ {F : Set E}, IsExposed ℝ K F → F.Nonempty → ¬ K ⊆ F →
    ∀ (u : E →ₗ[ℝ] ℝ) (c r : ℝ), (∀ x ∈ F, |u x+c| ≤ r) →
    ∃ v : E →ₗ[ℝ] ℝ, (∀ x ∈ F, v x = u x+c) ∧ ∀ x ∈ K, |v x| ≤ r

structure Central (K : Set E) : Prop where
  hull : ∃ S : Finset E, K = convexHull ℝ (S : Set E)
  zero : (0 : E) ∈ K
  symm : ∀ x ∈ K, -x ∈ K
  extend : LinearExtension K

theorem Central.compact (h : Central P) : IsCompact P := by
  obtain ⟨S,hS⟩ := h.hull
  rw [hS]
  exact S.finite_toSet.isCompact_convexHull ℝ

private theorem bound_hull {K : Set E} {v : E →ₗ[ℝ] ℝ} {r : ℝ}
    (hb : ∀ x ∈ K, |v x| ≤ r) :
    ∀ x ∈ convexHull ℝ K, |v x| ≤ r := by
  have hlo : convexHull ℝ K ⊆ {x | -r ≤ v x} := convexHull_min
    (fun x hx => (abs_le.mp (hb x hx)).1) (convex_halfSpace_ge v.isLinear _)
  have hhi : convexHull ℝ K ⊆ {x | v x ≤ r} := convexHull_min
    (fun x hx => (abs_le.mp (hb x hx)).2) (convex_halfSpace_le v.isLinear _)
  exact fun _ hx => abs_le.mpr ⟨hlo hx,hhi hx⟩

private theorem symmetric_hull {K : Set E} (hs : ∀ x ∈ K, -x ∈ K) :
    ∀ x ∈ convexHull ℝ K, -x ∈ convexHull ℝ K := by
  have h : K ⊆ -K := fun x hx => hs x hx
  have h' := convexHull_mono (𝕜 := ℝ) h
  rw [convexHull_neg] at h'
  exact fun _ hx => h' hx

private theorem no_zero (hs : ∀ x ∈ P, -x ∈ P) (hf : IsExposed ℝ P F)
    (hp : ¬ P ⊆ F) : (0:E) ∉ F := by
  intro h
  obtain ⟨l,hl⟩ := hf ⟨0,h⟩
  rw [hl] at h
  apply hp
  rw [hl]
  intro x hx
  refine ⟨hx,fun y hy => ?_⟩
  have hn := h.2 (-x) (hs x hx)
  rw [map_neg,map_zero] at hn
  have hh := h.2 y hy
  rw [map_zero] at hh
  linarith

theorem point_central : Central ({0} : Set E) := by
  refine ⟨⟨{0},by simp⟩,by simp,?_,?_⟩
  · simp
  intro F hf hn hp
  obtain ⟨x,hx⟩ := hn
  have hx' : x = 0 := hf.subset hx
  exact (hp (singleton_subset_iff.mpr (hx' ▸ hx))).elim

theorem segment_central (p : E) : Central (convexHull ℝ ({p,-p} : Set E)) := by
  let T : Finset E := {p,-p}
  let K := convexHull ℝ (T : Set E)
  have hs : ∀ x ∈ K, -x ∈ K := by
    apply symmetric_hull
    intro x hx
    simp only [T,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [T]
  have h0 : (0:E) ∈ K := by
    have hk := convex_convexHull ℝ (T : Set E)
    have hx : p ∈ K := subset_convexHull ℝ _ (show p ∈ T by simp [T])
    simpa [smul_neg] using hk hx (hs p hx) (a := 1/2) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
  rw [show ({p,-p} : Set E) = (T : Set E) by simp [T]]
  refine ⟨⟨T,rfl⟩,h0,hs,?_⟩
  intro F hf hn hp u c r hb
  obtain ⟨l,hl⟩ := hf hn
  have nt : (T.filter (· ∈ F)).Nonempty := by
    rw [← Finset.coe_nonempty,← convexHull_nonempty_iff (𝕜 := ℝ),exposed_hull hf]
    exact hn
  obtain ⟨x,hx⟩ := nt
  obtain ⟨ht,hxf⟩ := Finset.mem_filter.mp hx
  have hm := hxf
  rw [hl] at hm
  have hxpos : 0 < l x := by
    have hx0 := hm.2 0 h0
    rw [map_zero] at hx0
    apply lt_of_le_of_ne hx0
    intro h
    apply no_zero hs hf hp
    rw [hl]
    exact ⟨h0,fun z hz => by rw [map_zero,h]; exact hm.2 z hz⟩
  let v := u + (c/l x) • l.toLinearMap
  have he (y) (hy : y ∈ F) : v y = u y + c := by
    rw [hl] at hy
    have heq := le_antisymm (hm.2 y hy.1) (hy.2 x hm.1)
    change u y + c/l x * l y = _
    rw [heq,div_mul_cancel₀ _ hxpos.ne']
  refine ⟨v,he,bound_hull ?_⟩
  intro z hz
  have hx' : |v x| ≤ r := by rw [he x hxf]; exact hb x hxf
  have hpair : z = x ∨ z = -x := by
    simp only [T,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hz ht
    rcases ht with rfl | rfl <;> rcases hz with rfl | rfl <;> simp
  rcases hpair with rfl | rfl
  · exact hx'
  simpa using hx'

private theorem exposed_add {R : Set E} (hf : IsExposed ℝ (P+Q) R) (hn : R.Nonempty) :
    ∃ F G, IsExposed ℝ P F ∧ IsExposed ℝ Q G ∧ F.Nonempty ∧ G.Nonempty ∧ R = F + G := by
  obtain ⟨l,hl⟩ := hf hn
  let top (K : Set E) := {x ∈ K | ∀ y ∈ K, l y ≤ l x}
  have he : R = top P + top Q := by
    rw [hl]
    ext z
    constructor
    · rintro ⟨h,hz⟩
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
      refine mem_add.mpr ⟨x,⟨hx,?_⟩,y,⟨hy,?_⟩,rfl⟩
      · intro w hw
        simpa using hz (w+y) (mem_add.mpr ⟨w,hw,y,hy,rfl⟩)
      intro w hw
      simpa using hz (x+w) (mem_add.mpr ⟨x,hx,w,hw,rfl⟩)
    intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
    refine ⟨mem_add.mpr ⟨x,hx.1,y,hy.1,rfl⟩,?_⟩
    intro w hw
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hw
    rw [map_add,map_add]
    exact add_le_add (hx.2 a ha) (hy.2 b hb)
  obtain ⟨z,hz⟩ := hn
  rw [he] at hz
  obtain ⟨x,hx,y,hy,_⟩ := mem_add.mp hz
  exact ⟨_,_,fun _ => ⟨l,rfl⟩,fun _ => ⟨l,rfl⟩,⟨x,hx⟩,⟨y,hy⟩,he⟩

variable [FiniteDimensional ℝ E]

/-- The first factor is proper. Center the second factor using its true
extrema on G. The first factor absorbs the remaining constant. -/
private theorem product_left (hp : Central P) (hq : Central Q)
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q))
    (hf : IsExposed ℝ P F) (hg : IsExposed ℝ Q G) (nf : F.Nonempty) (ng : G.Nonempty)
    (hs : ¬ P ⊆ F) (u : E →ₗ[ℝ] ℝ) (c r : ℝ)
    (hb : ∀ z ∈ F + G, |u z + c| ≤ r) :
    ∃ v : E →ₗ[ℝ] ℝ, (∀ z ∈ F + G, v z = u z+c) ∧ ∀ z ∈ P+Q, |v z| ≤ r := by
  obtain ⟨a,ha,hmin⟩ := (hg.isCompact hq.compact).exists_isMinOn ng
    u.continuous_of_finiteDimensional.continuousOn
  obtain ⟨b,hb',hmax⟩ := (hg.isCompact hq.compact).exists_isMaxOn ng
    u.continuous_of_finiteDimensional.continuousOn
  let m := (u b + u a)/2
  let s := (u b - u a)/2
  have hsecond (y) (hy : y ∈ G) : |u y + -m| ≤ s := by
    unfold m s
    rw [abs_le]
    constructor <;> linarith [show u a ≤ u y from hmin hy,show u y ≤ u b from hmax hy]
  have hfirst (x) (hx : x ∈ F) : |u x + (c+m)| ≤ r-s := by
    have ha' := (abs_le.mp (hb (x+a) (mem_add.mpr ⟨x,hx,a,ha,rfl⟩))).1
    have hb'' := (abs_le.mp (hb (x+b) (mem_add.mpr ⟨x,hx,b,hb',rfl⟩))).2
    rw [map_add] at ha' hb''
    unfold m s
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨f,ft,fp⟩ := hp.extend hf nf hs u (c+m) (r-s) hfirst
  obtain ⟨g,gt,gq⟩ : ∃ g : E →ₗ[ℝ] ℝ, (∀ y ∈ G, g y = u y + -m) ∧
      ∀ y ∈ Q, |g y| ≤ s := by
    by_cases hs' : Q ⊆ G
    · have hm : m = 0 := by
        have h₁ : u a ≤ u (-b) := hmin (hs' (hq.symm b (hg.subset hb')))
        have h₂ : u (-a) ≤ u b := hmax (hs' (hq.symm a (hg.subset ha)))
        rw [map_neg] at h₁ h₂
        unfold m
        linarith
      exact ⟨u,by simp [hm],fun y hy => by simpa [hm] using hsecond y (hs' hy)⟩
    exact hq.extend hg ng hs' u (-m) s hsecond
  obtain ⟨v,vf,vg⟩ := glue hd f g
  refine ⟨v,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    rw [map_add,map_add,vf x (hf.subset hx),vg y (hg.subset hy),ft x hx,gt y hy]
    ring
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  rw [map_add,vf x hx,vg y hy]
  exact (abs_add_le _ _).trans (by linarith [fp x hx,gq y hy])

theorem Central.product (hp : Central P) (hq : Central Q)
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q)) : Central (P+Q) := by
  refine ⟨?_,mem_add.mpr ⟨0,hp.zero,0,hq.zero,zero_add _⟩,?_,?_⟩
  · obtain ⟨S,hs⟩ := hp.hull
    obtain ⟨T,ht⟩ := hq.hull
    exact ⟨S+T,by rw [hs,ht,Finset.coe_add,convexHull_add]⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    exact mem_add.mpr ⟨-x,hp.symm x hx,-y,hq.symm y hy,by abel⟩
  intro R hr hn hs u c r hb
  obtain ⟨F,G,hf,hg,nf,ng,rfl⟩ := exposed_add hr hn
  by_cases hh : P ⊆ F
  · have hh' : ¬Q ⊆ G := fun ht => hs (add_subset_add hh ht)
    rw [add_comm F G,add_comm P Q]
    rw [add_comm F G] at hb
    exact product_left hq hp hd.symm hg hf ng nf hh' u c r hb
  exact product_left hp hq hd hf hg nf ng hh u c r hb

omit [FiniteDimensional ℝ E] in
private theorem summand {K : Set E} (hp : Central P) (ha : P ⊆ K)
    (hf : IsExposed ℝ K F) (hn : (0:E) ∉ F) (u : E →ₗ[ℝ] ℝ) (c r : ℝ)
    (hr : 0 ≤ r) (hb : ∀ z ∈ F, |u z + c| ≤ r) :
    ∃ v : E →ₗ[ℝ] ℝ, (∀ z ∈ P ∩ F, v z = u z+c) ∧ ∀ z ∈ P, |v z| ≤ r := by
  rcases (P ∩ F).eq_empty_or_nonempty with he | he
  · refine ⟨0,?_,fun _ _ => by simpa using hr⟩
    simp [he]
  have h : IsExposed ℝ P (P ∩ F) := by
    obtain ⟨p,hp'⟩ := he
    obtain ⟨l,hl⟩ := hf ⟨p,hp'.2⟩
    intro _
    refine ⟨l,?_⟩
    rw [hl] at hp' ⊢
    ext x
    constructor
    · exact fun hx => ⟨hx.1,fun y hy => hx.2.2 y (ha hy)⟩
    exact fun hx => ⟨hx.1,ha hx.1,fun y hy => (hp'.2.2 y hy).trans (hx.2 p hp'.1)⟩
  exact hp.extend h he (fun hg => hn (hg hp.zero).2) u c r (fun x hx => hb x hx.2)

omit [FiniteDimensional ℝ E] in
theorem Central.free (hp : Central P) (hq : Central Q)
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q)) :
    Central (convexHull ℝ (P ∪ Q)) := by
  obtain ⟨S,hs⟩ := hp.hull
  obtain ⟨T,ht⟩ := hq.hull
  have hh : convexHull ℝ (P ∪ Q) = convexHull ℝ (↑(S ∪ T) : Set E) := by
    rw [hs,ht,Finset.coe_union,convexHull_convexHull_union_left,convexHull_convexHull_union_right]
  have hsym : ∀ z ∈ convexHull ℝ (P ∪ Q), -z ∈ convexHull ℝ (P ∪ Q) := by
    apply symmetric_hull
    rintro z (hz | hz)
    · exact Or.inl (hp.symm z hz)
    exact Or.inr (hq.symm z hz)
  refine ⟨⟨_,hh⟩,subset_convexHull ℝ _ (Or.inl hp.zero),hsym,?_⟩
  intro F hf hn hproper u c r hb
  obtain ⟨z,hz⟩ := hn
  have hr := (abs_nonneg _).trans (hb z hz)
  have h0 := no_zero hsym hf hproper
  obtain ⟨a,ha,ha'⟩ := summand hp (fun _ hx => subset_convexHull ℝ _ (Or.inl hx))
    hf h0 u c r hr hb
  obtain ⟨b,hb',hbb⟩ := summand hq (fun _ hx => subset_convexHull ℝ _ (Or.inr hx))
    hf h0 u c r hr hb
  obtain ⟨v,va,vb⟩ := glue hd a b
  refine ⟨v,?_,bound_hull ?_⟩
  · rw [hh] at hf
    rw [← exposed_hull hf]
    apply affine_agree_hull (u := fun x => v x) (v := fun x => u x+c)
      ⟨v,0,by simp⟩ ⟨u,c,fun _ => rfl⟩
    intro x hx
    obtain ⟨hx',hx''⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_union.mp hx' with hx' | hx'
    · have hxP : x ∈ P := hs.symm ▸ subset_convexHull ℝ _ hx'
      exact (va x hxP).trans (ha x ⟨hxP,hx''⟩)
    have hxQ : x ∈ Q := ht.symm ▸ subset_convexHull ℝ _ hx'
    exact (vb x hxQ).trans (hb' x ⟨hxQ,hx''⟩)
  rintro x (hx | hx)
  · rw [va x hx]
    exact ha' x hx
  rw [vb x hx]
  exact hbb x hx

theorem central (h : Hanner P) : Central P := by
  induction h with
  | point => exact point_central
  | segment x => exact segment_central x
  | product _ _ hd hp hq => exact hp.product hq hd
  | free _ _ hd hp hq => exact hp.free hq hd

theorem linear_extension (h : Hanner P) : LinearExtension P := h.central.extend

omit [FiniteDimensional ℝ E] in
theorem Central.extendsEffects (h : Central P) : ExtendsEffects P := by
  intro F inst hf u hu
  obtain ⟨w,hw,he⟩ := to_ambient u
  have hb (x) (hx : x ∈ F) : w x ∈ Icc (0:ℝ) 1 := by
    have h' := he ⟨x,mem_affineSpan ℝ hx⟩
    exact h'.symm ▸ hu ⟨x,hx⟩
  by_cases hp : P ⊆ F
  · exact ⟨w,hw,fun x => he ⟨x,mem_affineSpan ℝ x.property⟩,fun x hx => hb x (hp hx)⟩
  obtain ⟨p⟩ := inst
  obtain ⟨l,c,hl⟩ := hw
  obtain ⟨v,ve,vb⟩ := h.extend hf ⟨p,p.property⟩ hp l (c-1/2) (1/2) (by
    intro x hx
    rw [abs_le]
    constructor <;> linarith [hl x,(hb x hx).1,(hb x hx).2])
  refine ⟨fun x => v x + 1/2,⟨v,_,fun _ => rfl⟩,?_,?_⟩
  · intro x
    change v x + 1/2 = _
    rw [ve x x.property,← he ⟨x,mem_affineSpan ℝ x.property⟩]
    change l x + (c-1/2) + 1/2 = w x
    rw [hl]
    ring
  intro x hx
  constructor <;> linarith [(abs_le.mp (vb x hx)).1,(abs_le.mp (vb x hx)).2]

theorem extendsEffects (h : Hanner P) : ExtendsEffects P := h.central.extendsEffects

theorem face_extendsEffects (h : Hanner P) (hf : IsExposed ℝ P F) : ExtendsEffects F := by
  intro G inst hg u hu
  obtain ⟨S,hs⟩ := h.central.hull
  have hfg : IsExposed ℝ P G := by
    rw [hs] at hf ⊢
    exact exposed_trans hf hg
  obtain ⟨v,hv,he,hb⟩ := h.extendsEffects G hfg u hu
  exact ⟨v,hv,he,fun _ hx => hb _ (hf.subset hx)⟩

theorem face_cover (h : Hanner P) {S : Finset E}
    (hf : IsExposed ℝ P (convexHull ℝ (S : Set E))) : (polytope S).model.Cover :=
  (cover_iff_extendsEffects S).mpr (h.face_extendsEffects hf)

#print axioms Central.product
#print axioms Central.free
#print axioms linear_extension
#print axioms extendsEffects
#print axioms face_extendsEffects
#print axioms face_cover
end Hanner

section Copies
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {K : Set E} {L : Set U}

private theorem affine_comp {v : U → ℝ} (hv : v ∈ affineSpace U) (f : E →ᵃ[ℝ] U) :
    v ∘ f ∈ affineSpace E := by
  obtain ⟨a,c,h⟩ := hv
  refine ⟨a.comp f.linear,a (f 0)+c,?_⟩
  intro x
  have add : f x = f.linear x + f 0 := by
    simpa using (show f (x+0) = f.linear x + f 0 from f.map_vadd 0 x)
  simp only [Function.comp_apply,h,add,map_add,LinearMap.comp_apply,add_assoc]

/-- Extend a map from an intrinsic affine span to its whole ambient space.
No control away from the affine span is needed. -/
private theorem lift_map [Nonempty K] (a : (affineSpan ℝ K) →ᵃ[ℝ] U) :
    ∃ f : E →ᵃ[ℝ] U, ∀ x : affineSpan ℝ K, f x = a x := by
  obtain ⟨l,hl⟩ := a.linear.exists_extend
  obtain ⟨p⟩ := (inferInstance : Nonempty (affineSpan ℝ K))
  refine ⟨⟨fun x => l x + (a p - l p),l,?_⟩,?_⟩
  · intro x v
    change l (v+x) + (a p - l p) = l v + (l x + (a p - l p))
    rw [map_add,add_assoc]
  intro x
  have he := LinearMap.congr_fun hl (x -ᵥ p)
  rw [a.linearMap_vsub] at he
  change l ((x : E) - (p : E)) = a x - a p at he
  change l x + (a p - l p) = a x
  rw [map_sub] at he
  rw [← sub_eq_zero]
  calc
    _ = (l x - l p) - (a x - a p) := by abel
    _ = 0 := sub_eq_zero.mpr he

variable [FiniteDimensional ℝ E]

/-- Even between ambient spaces of unequal dimensions, a left inverse on
the designated body is enough. -/
theorem ExtendsEffects.affine_image (h : ExtendsEffects K) (f : E →ᵃ[ℝ] U)
    (g : U →ᵃ[ℝ] E) (hgf : ∀ x ∈ K, g (f x) = x) : ExtendsEffects (f '' K) := by
  intro A inst ha u hu
  let B := K ∩ f ⁻¹' A
  obtain ⟨p⟩ := inst
  obtain ⟨x,hx,hpx⟩ := ha.subset p.property
  have hn : B.Nonempty := ⟨x,hx,show f x ∈ A by rw [hpx]; exact p.property⟩
  have he : IsExposed ℝ K B := by
    obtain ⟨l,hl⟩ := ha ⟨p,p.property⟩
    let m := l.comp f.linear.toContinuousLinearMap
    have hem (y) : l (f y) = m y + l (f 0) := by
      have hy : f y = f.linear y + f 0 := by
        simpa using (show f (y+0) = f.linear y + f 0 from f.map_vadd 0 y)
      rw [hy,map_add]
      rfl
    intro _
    refine ⟨m,?_⟩
    unfold B
    rw [hl]
    ext y
    constructor
    · rintro ⟨hy,_,hh⟩
      refine ⟨hy,?_⟩
      intro z hz
      have hle := hh (f z) (mem_image_of_mem f hz)
      rw [hem z,hem y] at hle
      exact le_of_add_le_add_right hle
    rintro ⟨hy,hm⟩
    refine ⟨hy,mem_image_of_mem f hy,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [hem z,hem y]
    exact add_le_add_left (hm z hz) _
  let _ : Nonempty A := ⟨p⟩
  obtain ⟨w,hw,hwu⟩ := to_ambient u
  obtain ⟨v,hv,hv',hb⟩ := h.ambient he hn (affine_comp hw f) (by
    intro z hz
    have hz' : f z ∈ A := hz.2
    have heq : w (f z) = u ⟨f z,mem_affineSpan ℝ hz'⟩ :=
      hwu ⟨f z,mem_affineSpan ℝ hz'⟩
    change w (f z) ∈ Icc (0:ℝ) 1
    rw [heq]
    exact hu ⟨f z,hz'⟩)
  refine ⟨_,affine_comp hv g,?_,?_⟩
  · intro y
    obtain ⟨z,hz,he'⟩ := ha.subset y.property
    have hz' : z ∈ B := ⟨hz,show f z ∈ A by rw [he']; exact y.property⟩
    change v (g y) = _
    rw [← hwu ⟨y,mem_affineSpan ℝ y.property⟩]
    change v (g y) = w y
    rw [← he',hgf z hz]
    exact hv' z hz'
  rintro _ ⟨z,hz,rfl⟩
  simpa [hgf z hz] using hb z hz

/-- Invariance for genuine affine copies, using only an equivalence
between the two intrinsic affine spans. -/
theorem ExtendsEffects.affine_copy [Nonempty K] [Nonempty L] (h : ExtendsEffects K)
    (e : (affineSpan ℝ K) ≃ᵃ[ℝ] (affineSpan ℝ L))
    (he : ∀ x : affineSpan ℝ K, (e x : U) ∈ L ↔ (x : E) ∈ K) : ExtendsEffects L := by
  obtain ⟨f,hf⟩ := lift_map ((affineSpan ℝ L).subtype.comp e.toAffineMap)
  obtain ⟨g,hg⟩ := lift_map ((affineSpan ℝ K).subtype.comp e.symm.toAffineMap)
  have hf' (x : affineSpan ℝ K) : f x = (e x : U) := hf x
  have hg' (y : affineSpan ℝ L) : g y = (e.symm y : E) := hg y
  have hi : f '' K = L := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      let p : affineSpan ℝ K := ⟨x,mem_affineSpan ℝ hx⟩
      change f p ∈ L
      rw [hf']
      exact (he p).mpr hx
    intro hy
    let q : affineSpan ℝ L := ⟨y,mem_affineSpan ℝ hy⟩
    refine ⟨e.symm q,(he _).mp ?_,?_⟩
    · rw [e.apply_symm_apply]
      exact hy
    rw [hf',e.apply_symm_apply]
  have inv (x) (hx : x ∈ K) : g (f x) = x := by
    let p : affineSpan ℝ K := ⟨x,mem_affineSpan ℝ hx⟩
    change g (f p) = _
    rw [hf',hg',e.symm_apply_apply]
  exact hi ▸ h.affine_image f g inv

#print axioms ExtendsEffects.affine_copy

theorem Hanner.affine_face_copy {P : Set E} [Nonempty K] [Nonempty L] (hp : Hanner P)
    (hf : IsExposed ℝ P K) (e : (affineSpan ℝ K) ≃ᵃ[ℝ] (affineSpan ℝ L))
    (he : ∀ x : affineSpan ℝ K, (e x : U) ∈ L ↔ (x : E) ∈ K) :
    ExtendsEffects L :=
  (hp.face_extendsEffects hf).affine_copy e he

#print axioms Hanner.affine_face_copy
end Copies
end Winter
