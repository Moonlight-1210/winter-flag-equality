import WinterPolarity
import HannerDual

/-!
Opposite supports for disjoint exposed faces. The polar presentation
is constructed in the ambient Euclidean space. The finite descent
argument in HannerDual then applies to actual faces of the original body.
-/
noncomputable section
open Set
open scoped Classical Pointwise RealInnerProductSpace Topology
namespace Winter
open Makai
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P F G : Set E} {S T : Finset E}

namespace Opposite

def frame (hs : ∀ y ∈ T, -y ∈ T)
    (hi : (0:E) ∈ interior (convexHull ℝ (T : Set E))) :
    HannerDual.Model E ↥T where
  L y := innerₗ E y.val
  sym y := ⟨⟨-y.val,hs _ y.property⟩,fun v => by
    change ⟪-y.val,v⟫ = -⟪y.val,v⟫
    rw [inner_neg_left]⟩
  bounded d hd := by
    have hc : ContinuousAt (fun t : ℝ => t • d) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds
      (show convexHull ℝ (T : Set E) ∈ 𝓝 ((0:ℝ) • d) by
        simpa using mem_interior_iff_mem_nhds.mp hi))
    have hh : δ / 2 ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
      linarith
    by_contra! hn
    have hn' : (T : Set E) ⊆ {v | (innerₗ E).flip d v ≤ 0} :=
      fun y hy => hn ⟨y,hy⟩
    have h := convexHull_min hn' (convex_halfSpace_le ((innerₗ E).flip d).isLinear _) (hb hh)
    change ⟪(δ / 2) • d,d⟫ ≤ 0 at h
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq] at h
    exact (not_lt_of_ge h) (mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hd)))

variable (hs : ∀ y ∈ T, -y ∈ T)
    (hi : (0:E) ∈ interior (convexHull ℝ (T : Set E)))

theorem frame_body : (frame hs hi).P = polar (convexHull ℝ (T : Set E)) := by
  rw [polar_hull]
  ext x
  exact ⟨fun h y hy => h ⟨y,hy⟩,fun h y => h y.val y.property⟩

private def contact (T : Finset E) (x : E) :=
  {y ∈ convexHull ℝ (T : Set E) | ⟪y,x⟫ = 1}

variable [FiniteDimensional ℝ E]

private theorem contact_exposed {x : E} (hx : x ∈ polar (convexHull ℝ (T : Set E))) :
    IsExposed ℝ (convexHull ℝ (T : Set E)) (contact T x) := by
  rintro ⟨z,hz,hz'⟩
  refine ⟨((innerₗ E).flip x).toContinuousLinearMap,?_⟩
  ext y
  exact ⟨fun h => ⟨h.1,fun w hw => (hx w hw).trans_eq h.2.symm⟩,
    fun h => ⟨h.1,le_antisymm (hx y h.1) (hz'.symm.trans_le (h.2 z hz))⟩⟩

private theorem contact_eq {x : E} (hx : x ∈ polar (convexHull ℝ (T : Set E))) :
    contact T x = convexHull ℝ (↑(T.filter (fun y => ⟪y,x⟫ = 1)) : Set E) := by
  have he : T.filter (fun y => y ∈ contact T x) = T.filter (fun y => ⟪y,x⟫ = 1) :=
    Finset.filter_congr fun y hy => ⟨fun h => h.2,fun h => ⟨subset_convexHull ℝ _ hy,h⟩⟩
  rw [← he]
  exact (exposed_hull (contact_exposed hx)).symm



theorem frame_extends (he : ExtendsEffects (convexHull ℝ (T : Set E))) :
    (frame hs hi).Extends := by
  intro a ha ha' x hx
  rw [frame_body] at ha hx
  let D := T.filter (fun y => ⟪y,a⟫ = 1)
  obtain ⟨z,hz⟩ := ha'
  have hn : (contact T a).Nonempty := ⟨z.val,subset_convexHull ℝ _ z.property,hz⟩
  have hd : D.Nonempty := ⟨z.val,Finset.mem_filter.mpr ⟨z.property,hz⟩⟩
  let l := (innerₗ E).flip x
  obtain ⟨w,hw,hmin⟩ := D.exists_min_image l hd
  obtain ⟨hwt,hwa⟩ := Finset.mem_filter.mp hw
  have hv : (fun y => l y) ∈ affineSpace E := ⟨l,0,by simp⟩
  have hlo : contact T a ⊆ {y | l w ≤ l y} := by
    rw [contact_eq ha]
    exact convexHull_min hmin (convex_halfSpace_ge l.isLinear _)
  have hb (y : E) (hy : y ∈ contact T a) : l y ∈ Icc (l w) 1 := ⟨hlo hy,hx y hy.1⟩
  obtain ⟨v,⟨g,c,hg⟩,hve,hvb⟩ := he.interval (contact_exposed ha) hn hv hb
  obtain ⟨u,hu⟩ := (InnerProductSpace.toDual ℝ E).surjective g.toContinuousLinearMap
  have hval (j : ↥T) : (frame hs hi).L j u + c = v j := by
    rw [hg]
    change ⟪j.val,u⟫ + c = g j.val + c
    rw [real_inner_comm]
    exact congrArg (· + c) (congrArg (fun f : StrongDual ℝ E => f j.val) hu)
  refine ⟨u,c,?_,?_,?_⟩
  · intro j hj
    rw [hval]
    exact hve _ ⟨subset_convexHull ℝ _ j.property,hj⟩
  · intro j
    rw [hval]
    exact ⟨⟨w,hwt⟩,hwa,(hvb _ (subset_convexHull ℝ _ j.property)).1⟩
  intro j
  rw [hval]
  exact (hvb _ (subset_convexHull ℝ _ j.property)).2

omit [FiniteDimensional ℝ E] in
/-- A common representative is strictly below every bound that is
not tight on the whole face. -/
private theorem representative (hc : Convex ℝ F) (hn : F.Nonempty)
    (R : Finset E) (hb : ∀ y ∈ R, ∀ z ∈ F, ⟪y,z⟫ ≤ 1) :
    ∃ x ∈ F, ∀ y ∈ R, ⟪y,x⟫ = 1 → ∀ z ∈ F, ⟪y,z⟫ = 1 := by
  induction R using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,hx,by simp⟩
  | @insert y R hy ih =>
    obtain ⟨x,hx,hx'⟩ := ih (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    by_cases he : ∀ z ∈ F, ⟪y,z⟫ = 1
    · refine ⟨x,hx,?_⟩
      intro i hi h
      rcases Finset.mem_insert.mp hi with rfl|h'
      · exact he
      exact hx' i h' h
    push Not at he
    obtain ⟨v,hv,hv'⟩ := he
    let a := (1/2:ℝ)
    have ha : 0 ≤ a := by norm_num [a]
    refine ⟨a • x + a • v,hc hx hv ha ha (by norm_num [a]),?_⟩
    intro i hi h
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right] at h
    dsimp only [a] at h
    have h₁ := hb i hi x hx
    have h₂ := hb i hi v hv
    rcases Finset.mem_insert.mp hi with rfl|h'
    · exact (hv' (by linarith)).elim
    exact hx' i h' (by linarith)

theorem frame_face (hf : IsExposed ℝ (frame hs hi).P F)
    (hn : F.Nonempty) (hp : F ≠ (frame hs hi).P) :
    ∃ x ∈ (frame hs hi).P, (frame hs hi).active x ∧ (frame hs hi).face x = F := by
  have hq := frame_body hs hi
  have hk := T.finite_toSet.isCompact_convexHull ℝ
  have hd : polar (frame hs hi).P = convexHull ℝ (T : Set E) := by
    rw [hq,bipolar (convex_convexHull _ _) hk.isClosed (interior_subset hi)]
  have h0 : (0:E) ∈ interior (frame hs hi).P := by
    rw [hq]; exact polar_zero_interior hk.isBounded
  obtain ⟨v,hv,hv'⟩ := PolarFlags.witness h0 hd ⟨F,hn,hf⟩ hp
  have hc : Convex ℝ (frame hs hi).P := by rw [hq]; exact polar_convex _
  obtain ⟨x,hx,hx'⟩ := representative (hf.convex hc) hn T
    (fun y hy z hz => hf.subset hz ⟨y,hy⟩)
  have hxp := hf.subset hx
  have hxc : x ∈ polar (convexHull ℝ (T : Set E)) := hq ▸ hxp
  have hvm : v ∈ contact T x := ⟨hv,(real_inner_comm x v).trans ((hv' x hxp).mp hx)⟩
  rw [contact_eq hxc] at hvm
  refine ⟨x,hxp,?_,?_⟩
  · by_contra hn'
    have he : T.filter (fun y => ⟪y,x⟫ = 1) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy,h⟩ := Finset.mem_filter.mp hy
      exact hn' ⟨⟨y,hy⟩,h⟩
    simp [he] at hvm
  ext z
  constructor
  · intro hz
    apply (hv' z hz.1).mpr
    rw [real_inner_comm]
    have hsub : (↑(T.filter (fun y => ⟪y,x⟫ = 1)) : Set E) ⊆
        {y | (innerₗ E).flip z y = 1} := by
      intro y hy
      obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
      exact hz.2 ⟨y,hy⟩ hy'
    exact convexHull_min hsub (convex_hyperplane ((innerₗ E).flip z).isLinear _) hvm
  exact fun hz => ⟨hf.subset hz,fun y hy => hx' y y.property hy z hz⟩

theorem frame_opposite (he : ExtendsEffects (convexHull ℝ (T : Set E)))
    (hf : IsExposed ℝ (frame hs hi).P F) (hfn : F.Nonempty)
    (hg : IsExposed ℝ (frame hs hi).P G) (hgn : G.Nonempty) (hd : Disjoint F G) :
    ∃ v ∈ T, (∀ z ∈ F, ⟪v,z⟫ = 1) ∧ ∀ z ∈ G, ⟪v,z⟫ = -1 := by
  have hfp : F ≠ (frame hs hi).P := by
    intro h
    obtain ⟨z,hz⟩ := hgn
    exact Set.disjoint_left.mp hd (show z ∈ F by rw [h]; exact hg.subset hz) hz
  have hgp : G ≠ (frame hs hi).P := by
    intro h
    obtain ⟨z,hz⟩ := hfn
    exact Set.disjoint_left.mp hd hz (show z ∈ G by rw [h]; exact hf.subset hz)
  obtain ⟨x,hx,hxa,hxf⟩ := frame_face hs hi hf hfn hfp
  obtain ⟨a,ha,haa,hag⟩ := frame_face hs hi hg hgn hgp
  obtain ⟨j,hjx,hja⟩ := (frame hs hi).opposite (frame_extends hs hi he)
    ha hx haa hxa (by rw [hag,hxf]; exact hd.symm)
  rw [← hxf,← hag]
  refine ⟨j.val,j.property,fun z hz => hz.2 j hjx,?_⟩
  intro z hz
  obtain ⟨k,hk⟩ := (frame hs hi).sym j
  have hka : (frame hs hi).L k a = 1 := by rw [hk,hja]; norm_num
  change (frame hs hi).L j z = -1
  linarith [hz.2 k hka,hk z]

omit [FiniteDimensional ℝ E] in
theorem symmetric_generators (h : -P = P) (hT : convexHull ℝ (T : Set E) = P) :
    ∃ R : Finset E, (∀ y ∈ R, -y ∈ R) ∧ convexHull ℝ (R : Set E) = P := by
  let R := T ∪ T.image Neg.neg
  refine ⟨R,?_,?_⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with hy|hy
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [neg_neg]
    exact Finset.mem_union_left _ hx
  have hc : Convex ℝ P := hT ▸ convex_convexHull _ _
  refine Subset.antisymm (convexHull_min ?_ hc) ?_
  · intro y hy
    rcases Finset.mem_union.mp hy with hy|hy
    · exact hT ▸ subset_convexHull ℝ (T : Set E) hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [← h,Set.neg_mem_neg]
    exact hT ▸ subset_convexHull ℝ (T : Set E) hx
  rw [← hT]
  exact convexHull_mono (Finset.coe_subset.mpr (Finset.subset_union_left))

end Opposite

variable [FiniteDimensional ℝ E]

/-- Every pair of disjoint nonempty exposed faces of an origin-symmetric
full-dimensional polytope with the extension property lies on opposite
supports. The normal can be chosen in the actual Euclidean polar. -/
theorem opposite_faces (hs : affineSpan ℝ (S : Set E) = ⊤)
    (hsym : -convexHull ℝ (S : Set E) = convexHull ℝ (S : Set E))
    (he : ExtendsEffects (convexHull ℝ (S : Set E)))
    (hf : IsExposed ℝ (convexHull ℝ (S : Set E)) F) (hfn : F.Nonempty)
    (hg : IsExposed ℝ (convexHull ℝ (S : Set E)) G) (hgn : G.Nonempty) (hd : Disjoint F G) :
    ∃ v ∈ polar (convexHull ℝ (S : Set E)), (∀ z ∈ F, ⟪v,z⟫ = 1) ∧ ∀ z ∈ G, ⟪v,z⟫ = -1 := by
  have hc := convex_convexHull ℝ (S : Set E)
  have hk := S.finite_toSet.isCompact_convexHull ℝ
  have h0 := symmetric_zero_interior hc hsym
    (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hs)
  obtain ⟨T,ht⟩ := polar_finitely_generated S.finite_toSet h0
  obtain ⟨R,hr,hr'⟩ := Opposite.symmetric_generators (polar_neg hsym) ht
  have hi : (0:E) ∈ interior (convexHull ℝ (R : Set E)) := by
    rw [hr']
    exact polar_zero_interior hk.isBounded
  have hp : (Opposite.frame hr hi).P = convexHull ℝ (S : Set E) := by
    rw [Opposite.frame_body,hr',bipolar hc hk.isClosed (interior_subset h0)]
  have he' : ExtendsEffects (convexHull ℝ (R : Set E)) := by
    rw [hr']
    exact (extendsEffects_polar_iff hs hsym).mp he
  rw [← hp] at hf hg
  obtain ⟨v,hv,hvF,hvG⟩ := Opposite.frame_opposite hr hi he' hf hfn hg hgn hd
  exact ⟨v,hr' ▸ subset_convexHull ℝ (R : Set E) hv,hvF,hvG⟩

#print axioms Opposite.frame_extends
#print axioms Opposite.frame_face
#print axioms opposite_faces
end Winter





