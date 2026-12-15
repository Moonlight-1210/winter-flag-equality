import WinterHannerFace
import WinterPolar
import WinterJoinStep

/-!
Closure of Hanner faces under joins. The geometric input is the possibility
of prescribing affine values independently on the two parts. This is
verified below for the two hulls arising in the cloud's detachment case.
-/
noncomputable section
open Set Module WinterPolar
open scoped Classical
namespace Winter
variable {E U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P Q : Set E}

/-- One scalar affine function can be retained on P and set to zero on Q. -/
def JoinSplit (P Q : Set E) : Prop :=
  ∀ u ∈ affineSpace E, ∃ v ∈ affineSpace E,
    (∀ x ∈ P, v x = u x) ∧ ∀ y ∈ Q, v y = 0

theorem JoinSplit.symm (h : JoinSplit P Q) : JoinSplit Q P := by
  intro u hu
  obtain ⟨v,hv,hp,hq⟩ := h u hu
  exact ⟨u-v,(affineSpace E).sub_mem hu hv,fun x hx => by simp [hq x hx],
    fun x hx => by simp [hp x hx]⟩

theorem JoinSplit.scalar (h : JoinSplit P Q) (u : E →ᵃ[ℝ] ℝ) :
    ∃ v : E →ᵃ[ℝ] ℝ, (∀ x ∈ P, v x = u x) ∧ ∀ y ∈ Q, v y = 0 := by
  have hu : (fun x => u x) ∈ affineSpace E :=
    ⟨u.linear,u 0,fun x => by simpa using (show u (x+0) = u.linear x + u 0 from
      u.map_vadd 0 x)⟩
  obtain ⟨v,⟨l,c,hl⟩,hp,hq⟩ := h _ hu
  exact ⟨⟨v,l,by
    intro x y
    change v (y+x) = l y + v x
    rw [hl,map_add,hl,add_assoc]⟩,hp,hq⟩

theorem JoinSplit.vector [FiniteDimensional ℝ U] (h : JoinSplit P Q) (u : E →ᵃ[ℝ] U) :
    ∃ v : E →ᵃ[ℝ] U, (∀ x ∈ P, v x = u x) ∧ ∀ y ∈ Q, v y = 0 := by
  let I := Fin (finrank ℝ U)
  let e : U ≃ₗ[ℝ] (I → ℝ) := (finBasis ℝ U).equivFun
  let f (i : I) := ((LinearMap.proj i).comp e.toLinearMap).toAffineMap.comp u
  choose v hp hq using (fun i : I => h.scalar (f i))
  let a : E →ᵃ[ℝ] (I → ℝ) := AffineMap.pi v
  refine ⟨e.symm.toLinearMap.toAffineMap.comp a,?_,?_⟩
  · intro x hx
    have he : a x = e (u x) := funext (fun i => hp i x hx)
    change e.symm (a x) = u x
    rw [he,e.symm_apply_apply]
  intro y hy
  have he : a y = 0 := funext (fun i => hq i y hy)
  change e.symm (a y) = 0
  rw [he,map_zero]

theorem Cloud.Detaches.joinSplit {S T B : Finset E} (h : (polytope T).Detaches B S) :
    JoinSplit (convexHull ℝ (B : Set E)) (convexHull ℝ (↑(S \ B) : Set E)) := by
  intro u hu
  obtain ⟨v,hv,he⟩ := h.2.2 u hu
  have hv' : v ∈ affineSpace E := hv
  refine ⟨v,hv',affine_agree_hull hv' hu ?_,affine_agree_hull hv' (affineSpace E).zero_mem ?_⟩
  · intro x hx
    simp [he x (h.2.1.1 hx),hx]
  intro x hx
  obtain ⟨hs,hb⟩ := Finset.mem_sdiff.mp hx
  simp [he x hs,hb]

namespace HannerFace

/-- A segment product makes even an entire Hanner body a proper face. The
chosen linear functional is normalized to one on that face. -/
theorem proper (h : HannerFace P) :
    ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D) (_ : FiniteDimensional ℝ D)
      (A B : Set D) (f : D →ᵃ[ℝ] E) (g : E →ᵃ[ℝ] D) (l : D →L[ℝ] ℝ),
      Hanner A ∧ normFace A B l ∧ B.Nonempty ∧ f '' B = P ∧ ∀ x ∈ B, g (f x) = x := by
  obtain ⟨D,_,_,_,A,B,f,g,ha,hb,⟨p,hp⟩,rfl,hi⟩ := h
  let I := convexHull ℝ ({1,-1} : Set ℝ)
  have hc : Hanner I := Hanner.segment 1
  have ht : normFace ({1,-1} : Set ℝ) {1} (ContinuousLinearMap.id ℝ ℝ) := by
    constructor
    · intro x hx
      rcases hx with rfl | hx
      · exact le_rfl
      have hx' : x = -1 := hx
      rw [hx']
      norm_num
    ext x
    simp
    exact Or.inl
  have hr := ht.hull.exposed
  rw [convexHull_singleton] at hr
  have hh := hc.prod ha
  have he := exposed_product hr hb
  have hp' : ((1:ℝ),p) ∈ ({1} : Set ℝ) ×ˢ B := ⟨rfl,hp⟩
  have hm : ∃ z ∈ I ×ˢ A, z ∉ ({1} : Set ℝ) ×ˢ B := by
    refine ⟨(-1,p),⟨subset_convexHull ℝ _ (by simp),hb.subset hp⟩,?_⟩
    norm_num
  obtain ⟨l,hl,_⟩ := normalize hh.central.symm he hm hp'
  let a := f.comp (LinearMap.snd ℝ ℝ D).toAffineMap
  let b := (AffineMap.const ℝ E (1:ℝ)).prod g
  refine ⟨ℝ × D,_,_,inferInstance,_,_,a,b,l,hh,hl,⟨_,hp'⟩,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨⟨t,y⟩,⟨_,hy⟩,rfl⟩
      exact ⟨y,hy,rfl⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨(1,y),⟨rfl,hy⟩,rfl⟩
  rintro ⟨t,y⟩ ⟨ht,hy⟩
  exact Prod.ext (show (1:ℝ) = t from (show t = 1 from ht).symm) (hi y hy)

private theorem sum_face {A B : Set U} {C D : Set V} {l : U →L[ℝ] ℝ} {m : V →L[ℝ] ℝ}
    (hl : normFace A B l) (hm : normFace C D m) :
    IsExposed ℝ (convexHull ℝ (LinearMap.inl ℝ U V '' A ∪ LinearMap.inr ℝ U V '' C))
      (convexHull ℝ (LinearMap.inl ℝ U V '' B ∪ LinearMap.inr ℝ U V '' D)) := by
  apply normFace.exposed (l := l.coprod m)
  apply normFace.hull
  constructor
  · rintro _ (⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩)
    · simpa using hl.1 x hx
    simpa using hm.1 y hy
  rw [hl.2,hm.2]
  ext z
  constructor
  · rintro (⟨x,⟨hx,he⟩,rfl⟩ | ⟨y,⟨hy,he⟩,rfl⟩)
    · exact ⟨Or.inl ⟨x,hx,rfl⟩,by simpa using he⟩
    exact ⟨Or.inr ⟨y,hy,rfl⟩,by simpa using he⟩
  rintro ⟨(⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩),he⟩
  · exact Or.inl ⟨x,⟨hx,by simpa using he⟩,rfl⟩
  exact Or.inr ⟨y,⟨hy,by simpa using he⟩,rfl⟩

private theorem on_face {A B : Set U} {l : U →L[ℝ] ℝ}
    (h : normFace A B l) (f : U →ᵃ[ℝ] E) :
    ∃ a : U →ₗ[ℝ] E, ∀ x ∈ B, a x = f x := by
  refine ⟨f.linear + l.toLinearMap.smulRight (f 0),?_⟩
  intro x hx
  rw [h.2] at hx
  change f.linear x + l x • f 0 = f x
  rw [hx.2,one_smul]
  simpa using (show f (x+0) = f.linear x + f 0 from f.map_vadd 0 x).symm

/-- Join of affinely independent parts, with no common choice of dimension
or ambient Hanner polytope assumed. -/
theorem join (hp : HannerFace P) (hq : HannerFace Q) (hs : JoinSplit P Q) :
    HannerFace (convexHull ℝ (P ∪ Q)) := by
  obtain ⟨D,_,_,_,A,B,f,g,l,ha,hl,hb,hf,hi⟩ := hp.proper
  obtain ⟨W,_,_,_,C,J,u,v,m,hc,hm,hj,hu,hk⟩ := hq.proper
  obtain ⟨a,ha'⟩ := on_face hl f
  obtain ⟨b,hb'⟩ := on_face hm u
  obtain ⟨r,hr,hr'⟩ := hs.vector g
  obtain ⟨s,ht,ht'⟩ := hs.symm.vector v
  let d := (a.coprod b).toAffineMap
  let e := r.prod s
  let i := LinearMap.inl ℝ D W
  let j := LinearMap.inr ℝ D W
  let Z := i '' B ∪ j '' J
  have hi' (x) (hx : x ∈ B) : d (i x) = f x := by
    change a x + b 0 = f x
    rw [map_zero,add_zero,ha' x hx]
  have hj' (y) (hy : y ∈ J) : d (j y) = u y := by
    change a 0 + b y = u y
    rw [map_zero,zero_add,hb' y hy]
  have ze : d '' Z = P ∪ Q := by
    rw [show Z = i '' B ∪ j '' J from rfl,image_union,image_image,image_image,
      image_congr hi',image_congr hj',hf,hu]
  have inv : EqOn (e.comp d) (AffineMap.id ℝ (D × W)) Z := by
    rintro _ (⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩)
    · have hx' : f x ∈ P := hf ▸ mem_image_of_mem f hx
      change (r (d (i x)),s (d (i x))) = (x,0)
      rw [hi' x hx,hr _ hx',ht' _ hx',hi x hx]
    have hy' : u y ∈ Q := hu ▸ mem_image_of_mem u hy
    change (r (d (j y)),s (d (j y))) = (0,y)
    rw [hj' y hy,hr' _ hy',ht _ hy',hk y hy]
  refine ⟨D × W,_,_,inferInstance,_,convexHull ℝ Z,d,e,ha.free_prod hc,sum_face hl hm,
    ((hb.image i).mono subset_union_left).convexHull,?_,?_⟩
  · rw [d.image_convexHull,ze]
  exact fun _ hx => AffineMap.eqOn_affineSpan inv (convexHull_subset_affineSpan Z hx)

end HannerFace

/-- Combine the two actual hulls provided by a cloud detachment. -/
theorem Cloud.Detaches.hannerFace {S T B : Finset E} (h : (polytope T).Detaches B S)
    (hl : HannerFace (convexHull ℝ (B : Set E)))
    (hr : HannerFace (convexHull ℝ (↑(S \ B) : Set E))) :
    HannerFace (convexHull ℝ (S : Set E)) := by
  have hc := hl.join hr h.joinSplit
  rw [convexHull_convexHull_union_left,convexHull_convexHull_union_right,Finset.coe_sdiff,
    union_sdiff_cancel (Finset.coe_subset.mpr h.2.1.1)] at hc
  exact hc

theorem Cloud.Ex.strict_hull {S T B : Finset E} (h : (polytope T).Ex B S)
    (hs : ¬ S ⊆ B) : convexHull ℝ (B : Set E) ⊂ convexHull ℝ (S : Set E) := by
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp hs
  obtain ⟨hs',_,u,hu,hz,hp⟩ := h
  refine ⟨convexHull_mono (Finset.coe_subset.mpr hs'),?_⟩
  intro he
  have hu' : u ∈ affineSpace E := hu
  have h0 : u x = 0 := affine_agree_hull hu' (affineSpace E).zero_mem hz x
    (he (subset_convexHull ℝ _ hx))
  exact (hp x hx hx').ne' h0

theorem Cloud.Detaches.hannerFace_of_proper [FiniteDimensional ℝ E] {S T B : Finset E}
    (h : (polytope T).Detaches B S)
    (ih : ∀ G, IsExposed ℝ (convexHull ℝ (S : Set E)) G → G.Nonempty →
      G ⊂ convexHull ℝ (S : Set E) → HannerFace G) :
    HannerFace (convexHull ℝ (S : Set E)) := by
  obtain ⟨hl,hr⟩ := h.faces
  apply h.hannerFace
  · exact ih _ (exposed_of_cloud_ex hl) (Finset.coe_nonempty.mpr h.1).convexHull
      (hl.strict_hull h.2.1.2)
  have hs' : ¬ S ⊆ S \ B := by
    obtain ⟨x,hx⟩ := h.1
    exact fun hs => (Finset.mem_sdiff.mp (hs (h.2.1.1 hx))).2 hx
  exact ih _ (exposed_of_cloud_ex hr) (Finset.coe_nonempty.mpr hr.2.1).convexHull
    (hr.strict_hull hs')

#print axioms HannerFace.proper
#print axioms HannerFace.join
#print axioms Cloud.Detaches.hannerFace
#print axioms Cloud.Detaches.hannerFace_of_proper
end Winter
