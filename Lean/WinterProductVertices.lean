import WinterProductLoss
import WinterProductChart

/-! The geometric product case of the descent theorem. -/
noncomputable section
open scoped Classical Pointwise
open Set
namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Set E} {P F : Finset E}

private theorem add_unique (hd : Disjoint (vectorSpan ℝ X) (vectorSpan ℝ Y))
    {x y a b : E} (hx : x ∈ X) (hy : y ∈ Y) (ha : a ∈ X) (hb : b ∈ Y)
    (e : x+y = a+b) : x = a ∧ y = b := by
  have hu : x-a ∈ vectorSpan ℝ X := vsub_mem_vectorSpan ℝ hx ha
  have hv : b-y ∈ vectorSpan ℝ Y := vsub_mem_vectorSpan ℝ hb hy
  rw [show b-y = x-a by rw [show b = x+y-a from (eq_sub_iff_add_eq.mpr ((add_comm b a).trans e.symm))]; abel] at hv
  have h := sub_eq_zero.mp (Submodule.disjoint_def.mp hd _ hu hv)
  rw [h] at e
  exact ⟨h,add_left_cancel e⟩

theorem product_extremes (hx : HannerFace X) (hy : HannerFace Y)
    (hd : Disjoint (vectorSpan ℝ X) (vectorSpan ℝ Y)) :
    (X+Y).extremePoints ℝ = X.extremePoints ℝ + Y.extremePoints ℝ := by
  have e : convexHull ℝ (X.extremePoints ℝ + Y.extremePoints ℝ) = X + Y := by
    rw [convexHull_add,finite_extreme_hull hx.hull,finite_extreme_hull hy.hull]
  apply Subset.antisymm
  · conv => lhs; rw [← e]
    exact extremePoints_convexHull_subset
  intro z hz
  obtain ⟨x,hx',y,hy',rfl⟩ := mem_add.mp hz
  refine ⟨mem_add.mpr ⟨x,hx'.1,y,hy'.1,rfl⟩,?_⟩
  intro a ha b hb h
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp ha
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_add.mp hb
  obtain ⟨p,q,hp,hq,h1,e⟩ := h
  rw [smul_add,smul_add,add_add_add_comm] at e
  obtain ⟨ep,eq⟩ := add_unique hd (hx.convex hu hs hp.le hq.le h1)
    (hy.convex hv ht hp.le hq.le h1) hx'.1 hy'.1 e
  exact congrArg₂ (· + ·) (hx'.2 hu hs ⟨p,q,hp,hq,h1,ep⟩)
    (hy'.2 hv ht ⟨p,q,hp,hq,h1,eq⟩)

private theorem extreme_pair (hx : HannerFace X) (ht : X.Nontrivial) :
    (X.extremePoints ℝ).Nontrivial := by
  by_contra hn
  have hs := not_nontrivial_iff.mp hn
  obtain ⟨x,hx',y,hy,he⟩ := ht
  rw [← finite_extreme_hull hx.hull,hs.convex.convexHull_eq] at hx' hy
  exact he (hs hx' hy)

theorem true_subset (hf : F ⊆ vertices P) : vertices F = F := by
  refine Finset.Subset.antisymm (fun _ h => extremePoints_convexHull_subset (mem_vertices.mp h)) ?_
  intro x hx
  have he := mem_vertices.mp (hf hx)
  have hsub := convexHull_mono (𝕜 := ℝ) (show (F : Set E) ⊆ (vertices P : Set E) from hf)
  rw [vertices_hull] at hsub
  exact mem_vertices.mpr ⟨subset_convexHull ℝ _ hx,
    fun {_} ha {_} hb => he.2 (hsub ha) (hsub hb)⟩

theorem ProductShape.partners (hp : ProductShape (convexHull ℝ (F : Set E))) (hf : F ⊆ vertices P) :
    ∃ b T, (polytope P).Partners F b T ∧ ¬ F ⊆ T ∧ 1 < T.card := by
  obtain ⟨X,Y,nx,ny,hx,hy,hd,he⟩ := hp
  have e : (F : Set E) = X.extremePoints ℝ + Y.extremePoints ℝ := by
    rw [← product_extremes hx hy hd,← he]
    ext x
    exact (show x ∈ F ↔ x ∈ vertices F by rw [true_subset hf]).trans mem_vertices
  obtain ⟨x,hx',x',hx'',hne⟩ := extreme_pair hx nx
  obtain ⟨y,hy',y',hy'',hne'⟩ := extreme_pair hy ny
  let T := F.filter fun z => ∃ a ∈ X.extremePoints ℝ, z = a+y
  have memF (a) (ha : a ∈ X.extremePoints ℝ) (b) (hb : b ∈ Y.extremePoints ℝ) : a+b ∈ F := by
    change a+b ∈ (F : Set E)
    rw [e]
    exact mem_add.mpr ⟨_,ha,_,hb,rfl⟩
  have memT (a) (ha : a ∈ X.extremePoints ℝ) : a+y ∈ T :=
    Finset.mem_filter.mpr ⟨memF a ha _ hy',a,ha,rfl⟩
  let B := (fun b => x+b) '' Y.extremePoints ℝ
  refine ⟨x+y,T,Cloud.Partners.of_sum P (Finset.filter_subset _ _) (memT _ hx') (B:=B) ?_,
    ?_,Finset.one_lt_card.mpr ⟨_,memT _ hx',_,memT _ hx'',fun h => hne (add_right_cancel h)⟩⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨_,⟨b,hb,rfl⟩,w,hw,rfl⟩ := mem_add.mp hz
      obtain ⟨_,a,ha,rfl⟩ := Finset.mem_filter.mp hw
      exact ⟨_,memF _ ha _ hb,by dsimp; abel⟩
    rintro ⟨w,hw,rfl⟩
    rw [e] at hw
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hw
    exact mem_add.mpr ⟨_,mem_image_of_mem _ hb,_,memT a ha,by dsimp; abel⟩
  intro sub
  obtain ⟨_,a,ha,h⟩ := Finset.mem_filter.mp (sub (memF x hx' _ hy''))
  exact hne' (add_unique hd hx'.1 hy''.1 ha.1 hy'.1 h).2.symm

#print axioms ProductShape.partners
end Winter
