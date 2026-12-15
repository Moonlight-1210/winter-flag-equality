import WinterJoinFacet

/-! Extract the three structural alternatives for every Hanner face in
its actual ambient space. Directions of independent products and
independent prescription on joins are preserved under affine copies. -/
noncomputable section
open scoped Pointwise Classical
open Set WinterPolar
namespace Winter
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]

def ProductShape (K : Set E) : Prop :=
  ∃ A B : Set E, A.Nontrivial ∧ B.Nontrivial ∧ HannerFace A ∧ HannerFace B ∧
    Disjoint (vectorSpan ℝ A) (vectorSpan ℝ B) ∧ K = A + B

def JoinShape (K : Set E) : Prop :=
  ∃ A B : Set E, HannerFace A ∧ HannerFace B ∧ JoinSplit A B ∧ K = convexHull ℝ (A ∪ B)

def Structural (K : Set E) : Prop := HasCenter K ∨ ProductShape K ∨ JoinShape K

variable {P Q K : Set E}

theorem HasCenter.image (h : HasCenter K) (f : E →ᵃ[ℝ] D) : HasCenter (f '' K) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨f v + f 0,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨v-x,hv x hx,?_⟩
  have ha : f (v-x) = f.linear (v-x) + f 0 := by simpa using f.map_vadd 0 (v-x)
  have hb : f.linear (v-x) = f v - f x := f.linearMap_vsub v x
  rw [ha,hb]
  abel

theorem JoinSplit.image (h : JoinSplit P Q) (f : E →ᵃ[ℝ] D) (g : D →ᵃ[ℝ] E)
    (hi : ∀ x ∈ P ∪ Q, g (f x) = x) : JoinSplit (f '' P) (f '' Q) := by
  rintro u ⟨l,c,hu⟩
  have hf : (fun x => u (f x)) ∈ affineSpace E := by
    refine ⟨l.comp f.linear,l (f 0) + c,fun x => ?_⟩
    dsimp only
    rw [hu,show f x = f.linear x + f 0 by simpa using f.map_vadd 0 x,map_add,add_assoc]
    rfl
  obtain ⟨v,⟨a,b,hv⟩,hp,hq⟩ := h _ hf
  refine ⟨fun y => v (g y),⟨a.comp g.linear,a (g 0)+b,?_⟩,?_,?_⟩
  · intro y
    dsimp only
    rw [hv,show g y = g.linear y + g 0 by simpa using g.map_vadd 0 y,map_add,add_assoc]
    rfl
  · rintro _ ⟨x,hx,rfl⟩
    dsimp only
    rw [hi _ (.inl hx),hp x hx]
  rintro _ ⟨x,hx,rfl⟩
  dsimp only
  rw [hi _ (.inr hx),hq x hx]

private theorem left_dir {f : E →ᵃ[ℝ] D} {g : D →ᵃ[ℝ] E}
    (hi : ∀ x ∈ P, g (f x) = x) {x} (hx : x ∈ vectorSpan ℝ P) :
    g.linear (f.linear x) = x := by
  let M := LinearMap.ker ((g.linear.comp f.linear) - LinearMap.id)
  have hle : vectorSpan ℝ P ≤ M := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change g.linear (f.linear (x -ᵥ y)) - (x -ᵥ y) = 0
    rw [f.linearMap_vsub,g.linearMap_vsub,hi x hx,hi y hy,sub_self]
  exact sub_eq_zero.mp (show g.linear (f.linear x) - x = 0 from hle hx)

theorem image_disjoint (hd : Disjoint (vectorSpan ℝ P) (vectorSpan ℝ Q))
    (f₁ f₂ : E →ᵃ[ℝ] D) (g₁ g₂ : D →ᵃ[ℝ] E)
    (hi : ∀ x ∈ P, g₁ (f₁ x) = x) (hj : ∀ x ∈ Q, g₂ (f₂ x) = x)
    (hg : g₁.linear = g₂.linear) :
    Disjoint (vectorSpan ℝ (f₁ '' P)) (vectorSpan ℝ (f₂ '' Q)) := by
  rw [← f₁.map_vectorSpan,← f₂.map_vectorSpan]
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have he' : y = x := by
    calc
      _ = g₂.linear (f₂.linear y) := (left_dir hj hy).symm
      _ = g₁.linear (f₁.linear x) := by rw [he,hg]
      _ = x := left_dir hi hx
  subst y
  rw [Submodule.disjoint_def.mp hd x hx hy,map_zero]

theorem ProductShape.image (h : ProductShape K) (f : E →ᵃ[ℝ] D) (g : D →ᵃ[ℝ] E)
    (hi : ∀ x ∈ K, g (f x) = x) : ProductShape (f '' K) := by
  obtain ⟨P,Q,hp,hq,ha,hb,hd,rfl⟩ := h
  obtain ⟨x,hx⟩ := hp.nonempty
  obtain ⟨y,hy⟩ := hq.nonempty
  let a := f
  let b := f.linear.toAffineMap
  let u := (g.comp (AffineMap.id ℝ D + AffineMap.const ℝ D (b y))) - AffineMap.const ℝ D y
  let v := (g.comp (AffineMap.const ℝ D (a x) + AffineMap.id ℝ D)) - AffineMap.const ℝ D x
  have he (p q) : f (p+q) = a p + b q := by
    rw [add_comm]
    exact (f.map_vadd p q).trans (add_comm _ _)
  have hu (p) (h : p ∈ P) : u (a p) = p := by
    change g (a p + b y) - y = p
    rw [← he,hi _ (mem_add.mpr ⟨p,h,y,hy,rfl⟩),add_sub_cancel_right]
  have hv (q) (h : q ∈ Q) : v (b q) = q := by
    change g (a x + b q) - x = q
    rw [← he,hi _ (mem_add.mpr ⟨x,hx,q,h,rfl⟩),add_sub_cancel_left]
  have hg : u.linear = v.linear := by
    ext w
    simp [u,v]
  refine ⟨a '' P,b '' Q,hp.image_of_injOn (Set.LeftInvOn.injOn hu),
    hq.image_of_injOn (Set.LeftInvOn.injOn hv),ha.affine_image a u hu,hb.affine_image b v hv,
    image_disjoint hd a b u v hu hv hg,?_⟩
  ext z
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_add.mp hz
    exact mem_add.mpr ⟨a p,mem_image_of_mem _ hp,b q,mem_image_of_mem _ hq,(he _ _).symm⟩
  intro hz
  obtain ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩ := mem_add.mp hz
  exact ⟨p+q,mem_add.mpr ⟨p,hp,q,hq,rfl⟩,he _ _⟩

#print axioms ProductShape.image
end Winter

namespace Winter
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {K P Q F : Set E}

theorem Structural.image (h : Structural K) (f : E →ᵃ[ℝ] D) (g : D →ᵃ[ℝ] E)
    (hi : ∀ x ∈ K, g (f x) = x) : Structural (f '' K) := by
  rcases h with hc|h|⟨A,B,ha,hb,hj,rfl⟩
  · exact .inl (hc.image f)
  · exact .inr (.inl (h.image f g hi))
  have h' := fun x (hx : x ∈ A ∪ B) => hi x (subset_convexHull ℝ _ hx)
  exact .inr (.inr ⟨f '' A,f '' B,ha.affine_image f g (fun x hx => h' x (.inl hx)),
    hb.affine_image f g (fun x hx => h' x (.inr hx)),hj.image f g h',
    by rw [f.image_convexHull,image_union]⟩)

theorem Structural.translate (h : Structural K) (x : E) : Structural ({x} + K) := by
  let f := AffineMap.const ℝ E x + AffineMap.id ℝ E
  let g := AffineMap.id ℝ E - AffineMap.const ℝ E x
  have he : {x} + K = f '' K := by
    ext y
    rw [mem_add]
    constructor
    · rintro ⟨z,rfl,w,hw,rfl⟩
      exact ⟨w,hw,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨x,rfl,z,hz,rfl⟩
  rw [he]
  exact h.image f g (by intro y _; simp [g,f])

theorem HannerFace.convex (h : HannerFace K) : Convex ℝ K := by
  obtain ⟨S,rfl⟩ := h.hull
  exact convex_convexHull _ _

private theorem dir_le {A B : Set E} (hs : A ⊆ B) : vectorSpan ℝ A ≤ Submodule.span ℝ B := by
  rw [vectorSpan_def]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span (hs hx)) (Submodule.subset_span (hs hy))

private theorem reduce_sum [FiniteDimensional ℝ E] (hp : Hanner P) (hq : Hanner Q)
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q))
    (ip : ∀ A, IsExposed ℝ P A → A.Nonempty → Structural A)
    (iq : ∀ A, IsExposed ℝ Q A → A.Nonempty → Structural A)
    (hf : IsExposed ℝ (P+Q) F) (hn : F.Nonempty) : Structural F := by
  obtain ⟨A,B,ha,hb,na,nb,rfl⟩ := Hanner.exposed_add hf hn
  obtain ⟨x,hx⟩ := id na
  rcases eq_singleton_or_nontrivial hx with rfl | nta
  · exact (iq _ hb nb).translate x
  obtain ⟨y,hy⟩ := id nb
  rcases eq_singleton_or_nontrivial hy with rfl | ntb
  · rw [add_comm]
    exact (ip _ ha na).translate y
  exact .inr (.inl ⟨A,B,nta,ntb,HannerFace.of_exposed hp ha na,HannerFace.of_exposed hq hb nb,
    hd.mono (dir_le ha.subset) (dir_le hb.subset),rfl⟩)

#print axioms Structural.image
end Winter

namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K P Q F : Set E}

private theorem center_full (hp : Hanner P) : Structural P := by
  exact .inl ⟨0,fun x hx => by simpa using hp.central.symm x hx⟩

private theorem free_shape (hp : Hanner P) (hq : Hanner Q)
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q))
    (ip : ∀ A, IsExposed ℝ P A → A.Nonempty → Structural A)
    (iq : ∀ A, IsExposed ℝ Q A → A.Nonempty → Structural A)
    (hf : IsExposed ℝ (convexHull ℝ (P ∪ Q)) F) (hn : F.Nonempty) : Structural F := by
  by_cases eq : convexHull ℝ (P ∪ Q) ⊆ F
  · rw [Subset.antisymm hf.subset eq]
    exact center_full (.free hp hq hd)
  obtain ⟨x,hx⟩ := id hn
  obtain ⟨l,hl,_⟩ := normalize (Hanner.free hp hq hd).central.symm hf
    (Set.not_subset.mp eq) hx
  let A := {x ∈ P | l x = 1}
  let B := {x ∈ Q | l x = 1}
  have ha : normFace P A l :=
    ⟨fun y hy => hl.1 y (subset_convexHull ℝ _ (.inl hy)),rfl⟩
  have hb : normFace Q B l :=
    ⟨fun y hy => hl.1 y (subset_convexHull ℝ _ (.inr hy)),rfl⟩
  have hu : normFace (P ∪ Q) (A ∪ B) l := by
    refine ⟨fun y hy => hl.1 y (subset_convexHull ℝ _ hy),?_⟩
    ext y
    simp only [A,B,mem_union,mem_ofPred,or_and_right]
  have he : F = convexHull ℝ (A ∪ B) := hl.2.trans hu.hull.2.symm
  rcases A.eq_empty_or_nonempty with h0|na
  · rw [h0,empty_union] at he
    have he' := (HannerFace.of_hanner hq).convex
    have hb' : Convex ℝ B := hb.exposed.convex he'
    rw [hb'.convexHull_eq] at he
    exact he.symm ▸ iq B hb.exposed (he ▸ hn)
  rcases B.eq_empty_or_nonempty with h0|nb
  · rw [h0,union_empty] at he
    have he' := (HannerFace.of_hanner hp).convex
    have ha' : Convex ℝ A := ha.exposed.convex he'
    rw [ha'.convexHull_eq] at he
    exact he.symm ▸ ip A ha.exposed na
  refine .inr (.inr ⟨A,B,HannerFace.of_exposed hp ha.exposed na,
    HannerFace.of_exposed hq hb.exposed nb,?_,he⟩)
  rintro u ⟨g,c,hg⟩
  obtain ⟨v,hv,hv'⟩ := Hanner.glue hd (g + c • l.toLinearMap) 0
  refine ⟨fun y => v y,⟨v,0,by simp⟩,?_,?_⟩
  · intro y hy
    simp [hv y hy.1,hg y,hy.2]
  intro y hy
  exact hv' y hy.1

private theorem segment_shape {p : E}
    (hf : IsExposed ℝ (convexHull ℝ ({p,-p} : Set E)) F) (hn : F.Nonempty) : Structural F := by
  by_cases eq : convexHull ℝ ({p,-p} : Set E) ⊆ F
  · rw [Subset.antisymm hf.subset eq]
    exact center_full (.segment p)
  obtain ⟨x,hx⟩ := id hn
  obtain ⟨l,hl,_⟩ := normalize (Hanner.segment p).central.symm hf
    (Set.not_subset.mp eq) hx
  let A := {y ∈ ({p,-p} : Set E) | l y = 1}
  have ha : normFace ({p,-p} : Set E) A l :=
    ⟨fun y hy => hl.1 y (subset_convexHull ℝ _ hy),rfl⟩
  have he : F = convexHull ℝ A := hl.2.trans ha.hull.2.symm
  have hs : A.Subsingleton := by
    rintro y ⟨hy,hy'⟩ z ⟨hz,hz'⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hy hz
    rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> simp_all [map_neg] <;> linarith
  obtain ⟨w,hw⟩ := convexHull_nonempty_iff.mp (he ▸ hn : (convexHull ℝ A).Nonempty)
  rw [he,hs.eq_singleton_of_mem hw,convexHull_singleton]
  exact .inl ⟨w+w,by simp⟩

theorem Hanner.structure_of_face (hp : Hanner P) :
    ∀ F, IsExposed ℝ P F → F.Nonempty → Structural F := by
  induction hp with
  | point =>
    intro F hf hn
    rw [Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hn,fun x hx => hf.subset hx⟩]
    exact center_full Hanner.point
  | segment p => exact fun _ => segment_shape
  | product ha hb hd ia ib => exact fun _ => reduce_sum ha hb hd ia ib
  | free ha hb hd ia ib => exact fun _ => free_shape ha hb hd ia ib

omit [FiniteDimensional ℝ E] in
theorem HannerFace.structure_theorem (hk : HannerFace K) : Structural K := by
  obtain ⟨D,_,_,_,P,F,f,g,hp,hf,hn,rfl,hi⟩ := hk
  exact (hp.structure_of_face F hf hn).image f g hi

#print axioms HannerFace.structure_theorem
end Winter

namespace Winter
open Cloud
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S F : Finset E}

theorem JoinShape.detach (hj : JoinShape (convexHull ℝ (F : Set E)))
    (h : F ⊆ vertices S) :
    ∃ B, (polytope S).Detaches B F := by
  obtain ⟨P,Q,hp,hq,hs,he⟩ := hj
  have ht : (F : Set E) ⊆ P ∪ Q := by
    intro x hx
    have hu : convexHull ℝ (F : Set E) ⊆ convexHull ℝ (S : Set E) := by
      rw [← vertices_hull S]
      exact convexHull_mono (Finset.coe_subset.mpr h)
    have hh := inter_extremePoints_subset_extremePoints_of_subset hu
      ⟨subset_convexHull ℝ _ hx,mem_vertices.mp (h hx)⟩
    rw [he] at hh
    exact extremePoints_convexHull_subset hh
  have hpq : ∀ x ∈ P, x ∉ Q := by
    obtain ⟨v,_,ha,hb⟩ := hs _ (polytope S).unit
    intro x hx hx'
    exact one_ne_zero ((ha _ hx).symm.trans (hb _ hx'))
  let B := F.filter (· ∈ P)
  have hn : B.Nonempty := by
    obtain ⟨x,hx⟩ := hp.nonempty
    by_contra h0
    have hq' : (F : Set E) ⊆ Q := fun y hy =>
      (ht hy).resolve_left fun hy' => h0 ⟨y,Finset.mem_filter.mpr ⟨hy,hy'⟩⟩
    have hx' : x ∈ convexHull ℝ (F : Set E) := he.symm ▸ subset_convexHull ℝ _ (.inl hx)
    exact hpq x hx (convexHull_min hq' hq.convex hx')
  have hne : ¬ F ⊆ B := by
    intro sub
    obtain ⟨x,hx⟩ := hq.nonempty
    have hs' : (F : Set E) ⊆ P := fun y hy => (Finset.mem_filter.mp (sub hy)).2
    have hx' : x ∈ convexHull ℝ (F : Set E) := he.symm ▸ subset_convexHull ℝ _ (.inr hx)
    exact hpq x (convexHull_min hs' hp.convex hx') hx
  refine ⟨B,hn,⟨Finset.filter_subset _ _,hne⟩,?_⟩
  intro u hu
  obtain ⟨v,hv,ha,hb⟩ := hs u hu
  refine ⟨v,hv,fun z hz => ?_⟩
  by_cases hzp : z ∈ P
  · rw [if_pos (Finset.mem_filter.mpr ⟨hz,hzp⟩)]
    exact ha z hzp
  rw [if_neg (show z ∉ B from fun h' => hzp (Finset.mem_filter.mp h').2)]
  exact hb z ((ht hz).resolve_left hzp)

variable [FiniteDimensional ℝ E]

/-- Reduction for a minimal noncentrally symmetric counterexample. -/
theorem facet_reduction (he : ExtendsEffects (convexHull ℝ (S : Set E)))
    (ih : ∀ G, IsExposed ℝ (convexHull ℝ (S : Set E)) G → G.Nonempty →
      G ⊂ convexHull ℝ (S : Set E) → HannerFace G)
    (hn : ¬ HannerFace (convexHull ℝ (S : Set E)))
    (ha : ¬ HasCenter (convexHull ℝ (S : Set E)))
    (h : (polytope S).MaxFace F (vertices S)) :
    HasCenter (convexHull ℝ (F : Set E)) ∨ ProductShape (convexHull ℝ (F : Set E)) := by
  have hf : HannerFace (convexHull ℝ (F : Set E)) := by
    rw [← vertices_hull S] at ih
    exact ih _ (exposed_of_cloud_ex h.1) (Finset.coe_nonempty.mpr h.1.2.1).convexHull
      (h.1.strict_hull h.2.1.2)
  rcases hf.structure_theorem with h1|h2|h3
  · exact .inl h1
  · exact .inr h2
  obtain ⟨B,hb⟩ := h3.detach h.1.1
  exact (ha ((join_facet_step he h hb ih).resolve_left hn)).elim

#print axioms JoinShape.detach
#print axioms facet_reduction
end Winter
