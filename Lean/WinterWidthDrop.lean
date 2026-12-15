import WinterRigidity
import WinterMatchedProduct
import WinterMinimal

/-!
The strict-width-loss branch in the geometric dimension induction.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module Winter
namespace WinterSlices
universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {K B C : Set (ℝ × E)} {T : Set (ℝ × F)}

local instance (priority := high) : DecidableEq (ℝ × E) := fun a b => Classical.propDecidable (a=b)

section Geometry
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private def embed (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ℝ × E →ₗ[ℝ] ℝ × E × F :=
  (LinearMap.fst ℝ ℝ E).prod ((LinearMap.snd ℝ ℝ E).prod 0)

private def discard (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ℝ × E × F →ₗ[ℝ] ℝ × E :=
  (LinearMap.fst ℝ ℝ (E × F)).prod ((LinearMap.fst ℝ E F).comp (LinearMap.snd ℝ ℝ (E × F)))

private theorem transfer {A : Set E} {D : Set F} (g : E →ₗ[ℝ] F) (hg : MapsTo g A D)
    {x : E} (hx : x ∈ vectorSpan ℝ A) : g x ∈ vectorSpan ℝ D := by
  suffices vectorSpan ℝ A ≤ (vectorSpan ℝ D).comap g from this hx
  rw [vectorSpan_def]
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,z,hz,rfl⟩
  change g (y-z) ∈ vectorSpan ℝ D
  rw [map_sub]
  exact vsub_mem_vectorSpan ℝ (hg hy) (hg hz)

private theorem sync_disjoint (h : Disjoint (vectorSpan ℝ B) (vectorSpan ℝ C)) (T : Set (ℝ × F)) :
    Disjoint (vectorSpan ℝ (sync B T)) (vectorSpan ℝ (embed E F '' C)) := by
  rw [Submodule.disjoint_def]
  rintro ⟨t,x,y⟩ hp hq
  have he : (t,x) = (0:ℝ × E) := by
    apply Submodule.disjoint_def.mp h
    · exact transfer (D:=B) (discard E F) (fun _ h => h.1) hp
    exact transfer (D:=C) (discard E F) (by rintro _ ⟨p,hp,rfl⟩; exact hp) hq
  have hy : y ∈ vectorSpan ℝ ({0} : Set F) :=
    transfer ((LinearMap.snd ℝ E F).comp (LinearMap.snd ℝ ℝ (E × F)))
      (D:={0}) (by rintro _ ⟨_,_,rfl⟩; exact rfl) hq
  rw [vectorSpan_singleton,Submodule.mem_bot] at hy
  exact Prod.ext (congrArg (@Prod.fst ℝ E) he) (Prod.ext (congrArg Prod.snd he) hy)

/-- A summand living at constant height splits off the full synchronized body. -/
private theorem sync_sum {b : ℝ × E}
    (hs : B+C = (AffineEquiv.constVAdd ℝ (ℝ × E) b) '' K)
    (hh : ∀ c ∈ C, c.1 = b.1) (T : Set (ℝ × F)) :
    sync B T + embed E F '' C =
      (AffineEquiv.constVAdd ℝ (ℝ × E × F) (embed E F b)) '' sync K T := by
  ext z
  constructor
  · intro hz
    obtain ⟨⟨t,x,y⟩,⟨hx,hy⟩,_,⟨c,hc,rfl⟩,rfl⟩ := mem_add.mp hz
    have hp : (t,x) + c ∈ B+C := mem_add.mpr ⟨_,hx,_,hc,rfl⟩
    rw [hs] at hp
    obtain ⟨⟨s,w⟩,hw,he⟩ := hp
    change b + (s,w) = (t,x) + c at he
    have ht : s = t := by
      have h1 : b.1+s = t+c.1 := congrArg (@Prod.fst ℝ E) he
      linarith [hh c hc]
    subst s
    refine ⟨(t,w,y),⟨hw,hy⟩,?_⟩
    change embed E F b + (t,w,y) = (t,x,y) + embed E F c
    exact Prod.ext (congrArg (@Prod.fst ℝ E) he)
      (Prod.ext (congrArg Prod.snd he) (show (0:F)+y = y+0 by simp))
  rintro ⟨⟨t,x,y⟩,⟨hx,hy⟩,rfl⟩
  have hp : b + (t,x) ∈ B+C := by rw [hs]; exact ⟨(t,x),hx,rfl⟩
  obtain ⟨⟨s,w⟩,hw,c,hc,he⟩ := mem_add.mp hp
  have ht : s = t := by
    have h1 : s+c.1 = b.1+t := congrArg (@Prod.fst ℝ E) he
    linarith [hh c hc]
  subst s
  refine mem_add.mpr ⟨(t,w,y),⟨hw,hy⟩,_,mem_image_of_mem _ hc,?_⟩
  exact Prod.ext (congrArg (@Prod.fst ℝ E) he)
    (Prod.ext (congrArg Prod.snd he) (show y+(0:F) = 0+y by simp))

private theorem all_heights (hk : Layered K) (ht : Layered T) (p : ℝ × E) (hp : p ∈ K) :
    ∃ y, (p.1,p.2,y) ∈ sync K T := by
  obtain ⟨y,hy⟩ := ht.both.nonempty ht.convex (hk.decompose (t:=p.1) (x:=p.2) hp).1
  exact ⟨y,hp,hy⟩

private theorem sync_strict (hk : Layered K) (ht : Layered T) (h : B ⊂ K) :
    sync B T ⊂ sync K T := by
  refine ⟨fun _ hs => ⟨h.1 hs.1,hs.2⟩,?_⟩
  intro hin
  apply h.2
  intro p hp
  obtain ⟨y,hy⟩ := all_heights hk ht p hp
  exact (hin hy).1

private theorem sync_exposed (hk : Layered K) (ht : Layered T) (h : IsExposed ℝ K B) :
    IsExposed ℝ (sync K T) (sync B T) := by
  intro hn
  obtain ⟨⟨t,x,y⟩,hx,_⟩ := hn
  obtain ⟨l,hl⟩ := h ⟨(t,x),hx⟩
  let r : ℝ × E × F →L[ℝ] ℝ × E :=
    ⟨discard E F,continuous_fst.prodMk continuous_snd.fst⟩
  refine ⟨l.comp r,?_⟩
  rw [hl]
  ext z
  constructor
  · intro hz
    exact ⟨⟨hz.1.1,hz.2⟩,fun _ hw => hz.1.2 _ hw.1⟩
  intro hz
  refine ⟨⟨hz.1.1,?_⟩,hz.1.2⟩
  intro p hp
  obtain ⟨y,hy⟩ := all_heights hk ht p hp
  exact hz.2 _ hy

end Geometry

theorem sync_hanner_summand (m : Minimal (sync K T)) (hk : Layered K) (ht : Layered T)
    (hB : IsExposed ℝ K B) (hBn : B.Nonempty) (hBs : B ⊂ K)
    (hc : HannerFace C)
    (hd : Disjoint (vectorSpan ℝ B) (vectorSpan ℝ C)) {b : ℝ × E}
    (hs : B+C = (AffineEquiv.constVAdd ℝ (ℝ × E) b) '' K)
    (hh : ∀ c ∈ C, c.1 = b.1) : False := by
  obtain ⟨p,hp⟩ := hBn
  obtain ⟨y,hy⟩ := all_heights hk ht p (hB.subset hp)
  have hb := m.proper _ (sync_exposed hk ht hB)
    ⟨(p.1,p.2,y),hp,hy.2⟩ (sync_strict hk ht hBs)
  have hci := hc.affine_image (embed E F).toAffineMap (discard E F).toAffineMap (fun _ _ => rfl)
  have hp := hb.sum hci (sync_disjoint hd T)
  change HannerFace (sync B T + embed E F '' C) at hp
  rw [sync_sum hs hh T] at hp
  let e := AffineEquiv.constVAdd ℝ (ℝ × E × F) (embed E F b)
  have hi := hp.affine_image e.symm.toAffineMap e.toAffineMap (fun z _ => e.apply_symm_apply z)
  change HannerFace (e.symm '' (e '' sync K T)) at hi
  rw [image_image] at hi
  exact m.bad (by simpa using hi)

private theorem no_summand (m : Minimal (sync K T)) (hk : Layered K) (ht : Layered T)
    (hfin : FiniteHull K)
    (hB : IsExposed ℝ K B) (hBn : B.Nonempty) (hBs : B ⊂ K)
    (hC : IsExposed ℝ K C) (hCn : C.Nonempty) (hCs : C ⊂ K)
    (hd : Disjoint (vectorSpan ℝ B) (vectorSpan ℝ C)) {b : ℝ × E}
    (hs : B+C = (AffineEquiv.constVAdd ℝ (ℝ × E) b) '' K)
    (hh : ∀ c ∈ C, c.1 = b.1) : False := by
  have heK := sync_extends_left m.sharp hk ht
  have hle : dimK K ≤ dimK (sync K T) := by
    change adim K ≤ adim (sync K T)
    have h := adim_sync hk.convex ht.convex hk.both ht.both
    have hh := adim_cut ht.convex ht.both
      (by norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1)
    omega
  have hc := m.smaller (hfin.face hC) hCn (heK.on_face hfin hC)
    ((dimK_strict hC hCn hCs).trans_le hle)
  exact sync_hanner_summand m hk ht hB hBn hBs hc hd hs hh

variable {R : Finset (ℝ × E)}
local notation "body" R => convexHull ℝ (R : Set (ℝ × E))

theorem sync_mixed (m : Minimal (sync K T)) (hk : Layered K) (ht : Layered T)
    {v : F →L[ℝ] ℝ} (hw : width (cut T 1) v < width (cut T 0) v) :
    MixedBound K := by
  obtain ⟨S,hS⟩ := m.hull
  have he := m.sharp
  rw [hS] at he
  have hx : IsExposed ℝ (convexHull ℝ (S : Set (ℝ × E × F))) (sync K T) := by rw [← hS]
  intro Q L hq hmq hf hl
  exact mixed_face_bound he hx hk ht hq hmq hf hl v hw

private theorem top_vertex_singleton (m : Minimal (sync (body R) T)) (hk : Layered (body R))
    (ht : Layered T) (hU : vectorSpan ℝ (cut (body R) 0) = ⊤)
    {v : F →L[ℝ] ℝ} (hw : width (cut T 1) v < width (cut T 0) v) :
    ∃ b ∈ vertices R \ bottom (vertices R), ∀ c ∈ vertices R \ bottom (vertices R), c = b := by
  let A := polytope R
  let J := vertices R
  let D := bottom J
  let Z := J \ D
  have hF := hk.bottom_facet hU
  have hm0 : MixedBound (body R) := sync_mixed m hk ht hw
  have hm := hm0.layered_matches hk hU
  have hc : (polytope R).model.Cover := (cover_iff_extendsEffects R).mpr (sync_extends_left m.sharp hk ht)
  obtain ⟨b,hb⟩ := Finset.sdiff_nonempty.mpr hF.2.1.2
  refine ⟨b,hb,?_⟩
  by_contra one
  obtain ⟨x,hx⟩ := hF.1.2.1
  have hz : Z ⊆ J := Finset.sdiff_subset
  have hs : 1 < J.card := Finset.one_lt_card.mpr
    ⟨x,hF.1.1 hx,b,hz hb,fun he => (Finset.mem_sdiff.mp hb).2 (he ▸ hx)⟩
  have left := A.fibre_ex (hz hb) Z
  have right := Cloud.top_ex hc Cloud.Reached.root hF
  have hleft : ¬ J ⊆ A.fibre J Z b :=
    fun h => one (fun y hy => Cloud.unique_fibre hc Cloud.Reached.root hs hz hb hy (h (hz hy)))
  have hright : ¬ J ⊆ Z := fun h => (Finset.mem_sdiff.mp (h (hF.1.1 hx))).2 hx
  have he := hm.hull_sum hc Cloud.Reached.root hs hb
  have hex := exposed_of_cloud_ex left
  have hey := exposed_of_cloud_ex right
  have hes := left.strict_hull hleft
  have het := right.strict_hull hright
  change IsExposed ℝ (body J) (body (A.fibre J Z b)) at hex
  change IsExposed ℝ (body J) (body Z) at hey
  change (body (A.fibre J Z b)) ⊂ (body J) at hes
  change (body Z) ⊂ (body J) at het
  have hJ : (body J) = (body R) := vertices_hull R
  rw [hJ] at hex hey hes het
  rw [vertices_hull] at he
  refine no_summand m hk ht ⟨R,rfl⟩ hex
    (Finset.coe_nonempty.mpr left.2.1).convexHull hes hey
    (Finset.coe_nonempty.mpr right.2.1).convexHull het
    (Cloud.fibre_disjoint hc Cloud.Reached.root hs hz hb) he ?_
  have h1 (c) (hc : c ∈ Z) : c.1 = 1 :=
    (hk.heights c (hz hc)).resolve_left (fun h =>
      (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨hz hc,h⟩))
  have hu : (body Z) ⊆ {p | p.1 = b.1} :=
    convexHull_min (fun z hz => (h1 z hz).trans (h1 b hb).symm)
      (convex_hyperplane (LinearMap.fst ℝ ℝ E).isLinear _)
  exact fun _ hp => hu hp

omit [FiniteDimensional ℝ E] in
theorem Layered.top_hull (hk : Layered (body R)) :
    (body (↑(vertices R \ bottom (vertices R)) : Set (ℝ × E))) = ({1} : Set ℝ) ×ˢ cut (body R) 1 := by
  let C := ({1} : Set ℝ) ×ˢ cut (body R) 1
  obtain ⟨x,hx⟩ := hk.both.2
  have hb : IsExposed ℝ (body R) C := by
    intro _
    refine ⟨ContinuousLinearMap.fst ℝ ℝ E,?_⟩
    ext ⟨t,y⟩
    constructor
    · rintro ⟨ht,hy⟩
      change t = 1 at ht
      subst t
      refine ⟨hy,?_⟩
      rintro ⟨s,z⟩ hz
      exact (hk.decompose hz).1.2
    rintro ⟨hy,h'⟩
    have hh : (1:ℝ) ≤ t := h' (1,x) hx
    have h1 := le_antisymm (hk.decompose hy).1.2 hh
    subst t
    exact ⟨rfl,hy⟩
  rw [← vertices_hull R] at hb
  have h := exposed_hull hb
  have h' : vertices R \ bottom (vertices R) =
      @Finset.filter _ (fun z => z ∈ C) (fun z => Classical.propDecidable (z ∈ C))
      (vertices R) := by
    let _ : DecidablePred (fun z => z ∈ C) := fun z => Classical.propDecidable (z ∈ C)
    ext ⟨t,y⟩
    rw [Finset.mem_sdiff,Finset.mem_filter]
    constructor
    · rintro ⟨hz,hn⟩
      have ht : t = 1 := (hk.heights _ hz).resolve_left
        (fun h => hn (Finset.mem_filter.mpr ⟨hz,h⟩))
      subst t
      exact ⟨hz,rfl,(mem_vertices.mp hz).1⟩
    rintro ⟨hz,ht,_⟩
    change t = 1 at ht
    subst t
    exact ⟨hz,fun h => one_ne_zero (Finset.mem_filter.mp h).2⟩
  rw [h']
  exact h

theorem top_singleton (m : Minimal (sync K T)) (hk : Layered K) (ht : Layered T)
    (hfin : FiniteHull K) (hU : vectorSpan ℝ (cut K 0) = ⊤)
    {v : F →L[ℝ] ℝ} (hw : width (cut T 1) v < width (cut T 0) v) :
    ∃ x, cut K 1 = {x} := by
  obtain ⟨R,rfl⟩ := hfin
  obtain ⟨b,hb,hu⟩ := top_vertex_singleton m hk ht hU hw
  have he : vertices R \ bottom (vertices R) = {b} := by
    ext x
    rw [Finset.mem_singleton]
    exact ⟨hu x,by rintro rfl; exact hb⟩
  have hh := hk.top_hull
  rw [he,Finset.coe_singleton,convexHull_singleton] at hh
  refine ⟨b.2,?_⟩
  ext y
  constructor
  · intro hy
    have he : ((1:ℝ),y) ∈ ({1} : Set ℝ) ×ˢ cut (body R) 1 := ⟨rfl,hy⟩
    rw [← hh] at he
    exact congrArg Prod.snd (mem_singleton_iff.mp he)
  rintro rfl
  exact (show b ∈ ({1} : Set ℝ) ×ˢ cut (body R) 1 by rw [← hh]; exact rfl).2

theorem width_drop_of_span (hk : Layered K) (hU : vectorSpan ℝ (cut K 0) = ⊤)
    (hV : vectorSpan ℝ (cut K 1) ≠ ⊤) :
    ∃ v : E →L[ℝ] ℝ, width (cut K 1) v < width (cut K 0) v := by
  let M := vectorSpan ℝ (cut K 1)
  obtain ⟨d,hd⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hV)
  obtain ⟨f,hf,hf'⟩ := LinearMap.exists_extend_of_notMem (0 : M →ₗ[ℝ] ℝ) hd.2 1
  let v := f.toContinuousLinearMap
  obtain ⟨x,hx⟩ := hk.both.2
  have ht : v '' cut K 1 = {v x} := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hh : v (y-x) = 0 := LinearMap.congr_fun hf ⟨_,vsub_mem_vectorSpan ℝ hy hx⟩
      rw [map_sub] at hh
      exact sub_eq_zero.mp hh
    rintro rfl
    exact mem_image_of_mem _ hx
  refine ⟨v,?_⟩
  unfold width
  rw [ht,csSup_singleton,csInf_singleton,sub_self,sub_pos]
  have hco := (hk.cut_compact 0).image v.continuous
  have hb := hk.both.1
  by_contra! hn
  obtain ⟨p,hp⟩ := hb
  have hm : vectorSpan ℝ (cut K 0) ≤ LinearMap.ker f := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp,Submodule.span_le]
    rintro _ ⟨q,hq,rfl⟩
    change v (q-p) = 0
    rw [map_sub]
    apply sub_eq_zero.mpr
    have hh (a) (ha : a ∈ cut K 0) : v a = sSup (v '' cut K 0) :=
      le_antisymm (le_csSup hco.bddAbove (mem_image_of_mem v ha))
        (hn.trans (csInf_le hco.bddBelow (mem_image_of_mem v ha)))
    exact (hh q hq).trans (hh p hp).symm
  rw [hU] at hm
  have hzero : f d = 0 := hm Submodule.mem_top
  exact zero_ne_one (hzero.symm.trans hf')

theorem sync_swap (m : Minimal (sync K T)) : Minimal (sync T K) := by
  let e := (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.prodComm ℝ E F)
  have he : e.toLinearMap.toAffineMap '' sync K T = sync T K := by
    ext ⟨t,y,x⟩
    constructor
    · rintro ⟨⟨s,p,q⟩,⟨hp,hq⟩,he⟩
      change (s,q,p) = (t,y,x) at he
      cases he
      exact ⟨hq,hp⟩
    exact fun h => ⟨(t,x,y),⟨h.2,h.1⟩,rfl⟩
  rw [← he]
  exact m.image _ e.symm.toLinearMap.toAffineMap (fun _ _ => rfl)

#print axioms sync_mixed
#print axioms top_singleton
#print axioms width_drop_of_span
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Layered.sync_hull (hk : Layered K) (ht : Layered T) (hfin : FiniteHull (sync K T)) :
    Layered (sync K T) := by
  have hc : IsCompact (sync K T) := by
    obtain ⟨P,hP⟩ := hfin
    rw [hP]
    exact P.finite_toSet.isCompact_convexHull ℝ
  refine ⟨hc,convex_sync hk.convex ht.convex,hk.both.sync ht.both,?_⟩
  rintro ⟨t,x,y⟩ ⟨hx,hy⟩
  obtain ⟨hi,a,ha,b,hb,hxb⟩ := hk.decompose (t:=t) (x:=x) hx
  obtain ⟨_,c,hc,d,hd,hyd⟩ := ht.decompose (t:=t) (x:=y) hy
  have he : (1-t) • ((0:ℝ),a,c) + t • ((1:ℝ),b,d) = (t,x,y) :=
    Prod.ext (by simp) (Prod.ext hxb hyd)
  rw [← he]
  unfold layers
  refine (convex_convexHull ℝ _) (x:=(0,a,c)) (y:=(1,b,d)) ?_ ?_
    (sub_nonneg.mpr hi.2) hi.1 (by ring)
  · exact subset_convexHull ℝ _ (Or.inl ⟨rfl,ha,hc⟩)
  exact subset_convexHull ℝ _ (Or.inr ⟨rfl,hb,hd⟩)

theorem minimal_not_point_top (m : Minimal K) (hk : Layered K)
    (hU : vectorSpan ℝ (cut K 0) = ⊤) {x : E} (hx : cut K 1 = {x}) : False := by
  obtain ⟨S,hS⟩ := m.hull
  rw [hS] at m hk hU hx
  have hF := hk.bottom_facet hU
  have hc : (polytope S).model.Cover := (cover_iff_extendsEffects S).mpr m.sharp
  have hs : ∀ b ∈ vertices S \ bottom (vertices S), b = ((1:ℝ),x) := by
    intro b hb
    have hb' := subset_convexHull ℝ (↑(vertices S \ bottom (vertices S)) : Set (ℝ × E)) hb
    rw [hk.top_hull,hx] at hb'
    exact Prod.ext hb'.1 hb'.2
  have hm : (polytope S).Matches (bottom (vertices S)) (vertices S) := by
    intro z hz
    obtain ⟨b,hb⟩ := Finset.sdiff_nonempty.mpr hF.2.1.2
    refine ⟨b,hb,?_⟩
    rintro u hu hbin ⟨i,hi,j,hj,hne⟩
    exact (hne (congrArg u ((hs i hi).trans (hs j hj).symm))).elim
  apply m.bad
  have hp : ∀ G, IsExposed ℝ (body (vertices S)) G → G.Nonempty →
      G ⊂ (body (vertices S)) → HannerFace G := by
    rw [vertices_hull]
    exact m.proper
  rw [← vertices_hull S]
  exact hm.hannerFace_of_proper hc Cloud.Reached.root hF hp

/-- A strict width decrease on either side is impossible in the minimal
counterexample. This includes a zero-dimensional top on either side. -/
theorem no_width_drop [Nontrivial E] (m : Minimal (sync K T))
    (hk : Layered K) (ht : Layered T) (hK : FiniteHull K) (hT : FiniteHull T)
    (hU : vectorSpan ℝ (cut K 0) = ⊤) (hV : vectorSpan ℝ (cut T 0) = ⊤)
    (v : F →L[ℝ] ℝ) : width (cut T 0) v ≤ width (cut T 1) v := by
  by_contra! hw
  obtain ⟨x,hx⟩ := top_singleton m hk ht hK hU hw
  obtain ⟨u,hu⟩ := width_drop_of_span hk hU (by rw [hx,vectorSpan_singleton]; exact bot_ne_top)
  obtain ⟨y,hy⟩ := top_singleton (sync_swap m) ht hk hT hV hu
  refine minimal_not_point_top m (hk.sync_hull ht m.hull) ?_ (x:=(x,y)) ?_
  · rw [cut_sync,vectorSpan_prod_eq hk.both.1 ht.both.1,hU,hV,Submodule.prod_top]
  rw [cut_sync,hx,hy]
  exact singleton_prod_singleton

#print axioms no_width_drop
theorem sync_full_top [Nontrivial E] (m : Minimal (sync K T))
    (hk : Layered K) (ht : Layered T) (hK : FiniteHull K) (hT : FiniteHull T)
    (hU : vectorSpan ℝ (cut K 0) = ⊤) (hV : vectorSpan ℝ (cut T 0) = ⊤) :
    vectorSpan ℝ (cut T 1) = ⊤ := by
  by_contra hn
  obtain ⟨v,hv⟩ := width_drop_of_span ht hV hn
  exact hv.not_ge (no_width_drop m hk ht hK hT hU hV v)

theorem rectangle_full_top [Nontrivial E] [Nontrivial F]
    {U : Set E} {V : Set F} {S : Finset (ℝ × E × F)}
    (m : Minimal (convexHull ℝ (S : Set (ℝ × E × F))))
    (hu : U.Nonempty) (hv : V.Nonempty)
    (hU : vectorSpan ℝ U = ⊤) (hV : vectorSpan ℝ V = ⊤)
    (hr : ∀ x ∈ U, ∀ y ∈ V, ((0:ℝ),x,y) ∈ vertices S)
    (h0 : ∀ p ∈ vertices S, 0 ≤ p.1)
    (h1 : ∃ p ∈ vertices S, p.1 = 1) :
    let P := convexHull ℝ (S : Set (ℝ × E × F))
    vectorSpan ℝ (cut (projL P) 1) = ⊤ ∧ vectorSpan ℝ (cut (projR P) 1) = ⊤ := by
  intro P
  obtain ⟨R,W,hR,hW,hs,hK,hT,_⟩ := rectangle_descent m.sharp hu hv hU hV hr h0 h1
  have hm : Minimal (sync (projL P) (projR P)) := by rw [← hs]; exact m
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  have hL : vectorSpan ℝ (cut (projL P) 0) = ⊤ := top_unique (by
    rw [← hU]
    apply vectorSpan_mono ℝ
    exact fun z hz => ⟨y,(mem_vertices.mp (hr z hz y hy)).1⟩)
  have hRi : vectorSpan ℝ (cut (projR P) 0) = ⊤ := top_unique (by
    rw [← hV]
    apply vectorSpan_mono ℝ
    exact fun z hz => ⟨x,(mem_vertices.mp (hr x hx z hz)).1⟩)
  exact ⟨sync_full_top (sync_swap hm) hT hK ⟨W,hW⟩ ⟨R,hR⟩ hRi hL,
    sync_full_top hm hK hT ⟨R,hR⟩ ⟨W,hW⟩ hL hRi⟩

#print axioms sync_full_top
#print axioms rectangle_full_top
end WinterSlices



