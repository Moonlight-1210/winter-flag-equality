import WinterAntipodal

/-! On any affine copy of a Hanner face, two disjoint nonempty
exposed faces can be separated by an affine effect. -/
noncomputable section
open scoped Classical
open Set AffineExtension
namespace Winter
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {K F G : Set E}

private theorem pullback_face [FiniteDimensional ℝ D] {B : Set D} (f : D →ᵃ[ℝ] E)
    (hf : IsExposed ℝ (f '' B) F) (nf : F.Nonempty) :
    IsExposed ℝ B (B ∩ f ⁻¹' F) ∧ (B ∩ f ⁻¹' F).Nonempty := by
  obtain ⟨p,hp⟩ := id nf
  obtain ⟨x,hx,hpx⟩ := hf.subset hp
  refine ⟨?_,x,hx,show f x ∈ F by rwa [hpx]⟩
  obtain ⟨l,hl⟩ := hf nf
  let m := l.comp f.linear.toContinuousLinearMap
  have hem (y) : l (f y) = m y + l (f 0) := by
    have hy : f y = f.linear y + f 0 := by
      simpa using (show f (y+0) = f.linear y + f 0 from f.map_vadd 0 y)
    rw [hy,map_add]
    rfl
  intro _
  refine ⟨m,?_⟩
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

theorem HannerFace.antipodal (h : HannerFace K) (hf : IsExposed ℝ K F)
    (hg : IsExposed ℝ K G) (nf : F.Nonempty) (ng : G.Nonempty) (hd : Disjoint F G) :
    ∃ u ∈ affineSpace E, (∀ x ∈ K, 0 ≤ u x ∧ u x ≤ 1) ∧
      (∀ x ∈ F, u x = 1) ∧ ∀ x ∈ G, u x = 0 := by
  obtain ⟨D,_,_,_,P,B,f,g,hp,hb,_,rfl,hi⟩ := h
  obtain ⟨hf',nf'⟩ := pullback_face f hf nf
  obtain ⟨hg',ng'⟩ := pullback_face f hg ng
  obtain ⟨T,ht⟩ := hp.central.hull
  subst P
  have hd' : Disjoint (B ∩ f ⁻¹' F) (B ∩ f ⁻¹' G) := Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp hd hx.2 hy.2
  obtain ⟨v,hv,h1,h0⟩ := hp.antipodal (exposed_trans hb hf') (exposed_trans hb hg') nf' ng' hd'
  let u := fun x => (v (g x) + 1) / 2
  have hu : u ∈ affineSpace E := by
    refine ⟨(1/2:ℝ) • (v.comp g.linear),(v (g 0)+1)/2,fun x => ?_⟩
    have e : g x = g.linear x + g 0 := by
      simpa using (show g (x+0) = g.linear x + g 0 from g.map_vadd 0 x)
    change (v (g x) + 1) / 2 = 1/2 * v (g.linear x) + _
    rw [e,map_add]
    ring
  have eq (x) (hx : x ∈ B) : u (f x) = (v x + 1) / 2 := by simp [u,hi _ hx]
  refine ⟨u,hu,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [eq _ hx]
    constructor <;> linarith [abs_le.mp (hv x (hb.subset hx))]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := hf.subset hx
    rw [eq _ hy,h1 _ ⟨hy,hx⟩]
    norm_num
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hg.subset hx
  rw [eq _ hy,h0 _ ⟨hy,hx⟩]
  norm_num

variable {P S U V : Finset E}

theorem Cloud.Ex.disjoint_hull (hu : (polytope P).Ex U S)
    (hv : V ⊆ S) (hd : Disjoint U V) :
    Disjoint (convexHull ℝ (U : Set E)) (convexHull ℝ (V : Set E)) := by
  obtain ⟨_,_,u,h,h0,h1⟩ := hu
  have h' : u ∈ affineSpace E := h
  obtain ⟨l,a,he⟩ := h
  have hh : convexHull ℝ (V : Set E) ⊆ {x | -a < l x} := by
    apply convexHull_min _ (convex_halfSpace_gt l.isLinear _)
    intro x hx
    change -a < l x
    linarith [h1 _ (hv hx) (fun e => Finset.disjoint_left.mp hd e hx),he x]
  apply Set.disjoint_left.mpr
  intro i hi hj
  have e : u i = 0 := affine_agree_hull h' (affineSpace E).zero_mem h0 i hi
  linarith [he i,show -a < l i from hh hj]

theorem HannerFace.separate [FiniteDimensional ℝ E] (h : HannerFace (convexHull ℝ (S : Set E)))
    (hu : (polytope P).Ex U S) (hv : (polytope P).Ex V S) (hd : Disjoint U V) :
    ∃ u ∈ (polytope P).V, Effect S u ∧ (∀ x ∈ U, u x = 1) ∧ ∀ x ∈ V, u x = 0 := by
  obtain ⟨u,hu',hbd,h1,h0⟩ := h.antipodal (exposed_of_cloud_ex hu) (exposed_of_cloud_ex hv)
    (Finset.coe_nonempty.mpr hu.2.1).convexHull (Finset.coe_nonempty.mpr hv.2.1).convexHull
    (hu.disjoint_hull hv.1 hd)
  exact ⟨u,hu',fun _ hx => hbd _ (subset_convexHull ℝ _ hx),
    fun _ hx => h1 _ (subset_convexHull ℝ _ hx),fun _ hx => h0 _ (subset_convexHull ℝ _ hx)⟩

#print axioms HannerFace.antipodal
#print axioms HannerFace.separate
end Winter
