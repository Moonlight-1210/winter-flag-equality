import WinterMatchedProduct

/-!
A centrally symmetric bottom facet forces matching on all varying binary
coordinates. This avoids classifying centrally symmetric bodies or imposing
any indecomposability assumption on the facet.
-/
noncomputable section
open Set AffineExtension
open scoped Classical
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {F S : Finset L} {τ : L → L}

structure Reflection (A : Cloud L) (F : Finset L) (τ : L → L) : Prop where
  mem : ∀ x ∈ F, τ x ∈ F
  invol : ∀ x ∈ F, τ (τ x) = x
  sum : ∀ u ∈ A.V, ∀ x ∈ F, ∀ y ∈ F, u x + u (τ x) = u y + u (τ y)

namespace Reflection

/-- Perturb the objective exposing x so that it also has a unique minimum
on the top, then lower the whole top layer below the bottom. -/
theorem paired_extrema (hτ : A.Reflection F τ)
    (hc : A.model.Cover) (hr : A.Reached S) (hf : A.MaxFace F S)
    {x : L} (hx : x ∈ F) :
    ∃ a ∈ S \ F, ∃ v ∈ A.V, (∀ z ∈ S, v z ≤ v a → z = a) ∧
      ∀ z ∈ S, v (τ x) ≤ v z → z = τ x := by
  let T := S \ F
  have ft : F ⊆ A.P := Finset.Subset.trans hf.1.1 (A.inside hr)
  have tn : T.Nonempty := Finset.sdiff_nonempty.mpr hf.2.1.2
  obtain ⟨r,hr',hrx,rpos⟩ := A.exposed x (ft hx)
  obtain ⟨a,ha,hmin⟩ := T.exists_min_image r tn
  obtain ⟨has,haf⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨s,hs,hsa,spos⟩ := A.exposed a (A.inside hr has)
  obtain ⟨p,_,hmax⟩ := F.exists_max_image (fun y => s x / r y) hf.1.2.1
  let t := s x / r p
  have ht : 0 ≤ t := by simpa [hrx] using hmax x hx
  let u := t • r + s
  have hu : u ∈ A.V := A.V.add_mem (A.V.smul_mem _ hr') hs
  have hm (y) (hy : y ∈ F) (hn : y ≠ x) : u x < u y := by
    have hty : s x ≤ t * r y := (div_le_iff₀ (rpos y (ft hy) hn)).mp (hmax y hy)
    have hsy := spos y (ft hy) (fun he => haf (he ▸ hy))
    change t*r x + s x < t*r y + s y
    rw [hrx,mul_zero]
    linarith
  have hm' (y) (hy : y ∈ F) : u x ≤ u y := by
    by_cases he : y = x
    · exact he.symm ▸ le_rfl
    exact (hm y hy he).le
  have ha' (y) (hy : y ∈ T) (hn : y ≠ a) : u a < u y := by
    have hsy := spos y (A.inside hr (Finset.mem_sdiff.mp hy).1) hn
    change t*r a + s a < t*r y + s y
    linarith [mul_le_mul_of_nonneg_left (hmin y hy) ht]
  obtain ⟨b,_,hmax'⟩ := T.exists_max_image u tn
  obtain ⟨k,hk,h0,h1⟩ := height_one hc hr hf
  let c := u b - u x + 1
  let v := u - c • k
  have hbot (y) (hy : y ∈ F) : v y = u y := by simp [v,h0 y hy]
  have htop (y) (hy : y ∈ T) : v y = u y - c := by
    simp [v,show k y = 1 from h1 ⟨y,Finset.mem_sdiff.mp hy⟩]
  have hl (y) (hy : y ∈ T) (z) (hz : z ∈ F) : v y < v z := by
    rw [htop y hy,hbot z hz]
    unfold c
    linarith [hmax' y hy,hm' z hz]
  refine ⟨a,ha,v,A.V.sub_mem hu (A.V.smul_mem _ hk),?_,?_⟩
  · intro z hz h
    by_contra hn
    by_cases hzf : z ∈ F
    · exact (hl a ha z hzf).not_ge h
    have hzt : z ∈ T := Finset.mem_sdiff.mpr ⟨hz,hzf⟩
    rw [htop z hzt,htop a ha] at h
    linarith [ha' z hzt hn]
  intro z hz h
  by_cases hzf : z ∈ F
  · by_contra hn
    have hne : τ z ≠ x := fun he => hn ((hτ.invol z hzf).symm.trans (congrArg τ he))
    rw [hbot z hzf,hbot _ (hτ.mem x hx)] at h
    linarith [hm _ (hτ.mem z hzf) hne,hτ.sum u hu x hx z hzf]
  exact ((hl z (Finset.mem_sdiff.mpr ⟨hz,hzf⟩) _ (hτ.mem x hx)).not_ge h).elim

/-- In a varying bit, the bottom level zero extends to a facet of the
whole configuration. A nonnegative test vanishing there is automatically
proportional to that bit. -/
theorem varying_zero (hτ : A.Reflection F τ)
    (hc : A.model.Cover) (hr : A.Reached S) (hf : A.MaxFace F S)
    {x : L} (hx : x ∈ F) {u : Func L} (hu : u ∈ A.V)
    (hb : ∀ z ∈ S, u z = 0 ∨ u z = 1) (hv : Varies (S \ F) u) (hz : u x = 0) :
    u (τ x) = 1 ∧ A.MaxFace (S.filter fun z => u z = 0) S := by
  obtain ⟨a,ha,b,hb',hne⟩ := hv
  let p : Top F S := ⟨a,Finset.mem_sdiff.mp ha⟩
  let q : Top F S := ⟨b,Finset.mem_sdiff.mp hb'⟩
  have hx' : u (τ x) = 1 := by
    rcases hb _ (hf.1.1 (hτ.mem x hx)) with h0 | h1
    · exfalso
      apply hne
      apply agree_top hc hr hf hu _ p q
      intro y hy
      have h := hτ.sum u hu x hx y hy
      rcases hb y (hf.1.1 hy) with ht | ht <;>
        rcases hb _ (hf.1.1 (hτ.mem y hy)) with hj | hj <;> linarith
    exact h1
  obtain ⟨r,hr0⟩ : ∃ r : Top F S, u r = 0 := by
    rcases hb a p.2.1 with h | h
    · exact ⟨p,h⟩
    rcases hb b q.2.1 with h' | h'
    · exact ⟨q,h'⟩
    exact (hne (h.trans h'.symm)).elim
  have he := A.zeros hu (fun z hz' => by
    rcases hb z hz' with h | h <;> linarith) (hf.1.1 hx) hz
  refine ⟨hx',he,⟨he.1,fun h => zero_ne_one
    (((Finset.mem_filter.mp (h (hf.1.1 (hτ.mem x hx)))).2).symm.trans hx')⟩,?_⟩
  rintro G ⟨hgs,_,w,hw,hw0,hwp⟩ hfg hg
  let c := w (τ x)
  have van (z) (h : z ∈ S) (he' : u z = 0) : w z = 0 :=
    hw0 _ (hfg (Finset.mem_filter.mpr ⟨h,he'⟩))
  let d := w - c • u
  have hd := A.V.sub_mem hw (A.V.smul_mem c hu)
  have hdf (y) (hy : y ∈ F) : d y = 0 := by
    change w y - w (τ x) * u y = 0
    rcases hb y (hf.1.1 hy) with h | h
    · simp [van y (hf.1.1 hy) h,h]
    have h' : u (τ y) = 0 := by linarith [hτ.sum u hu x hx y hy]
    rw [h,mul_one]
    linarith [hτ.sum w hw x hx y hy,van x (hf.1.1 hx) hz,
      van _ (hf.1.1 (hτ.mem y hy)) h']
  have hs (y) (hy : y ∈ S) : w y = c * u y := by
    apply sub_eq_zero.mp
    change d y = 0
    by_cases hyf : y ∈ F
    · exact hdf y hyf
    have hh : d y = d r := agree_top hc hr hf hd hdf ⟨y,hy,hyf⟩ r
    rw [hh]
    simp [d,hr0,van _ r.2.1 hr0]
  have hc' : c ≠ 0 := by
    obtain ⟨y,hy,hn⟩ := Finset.not_subset.mp hg.2
    intro hc'
    exact (hwp y hy hn).ne' (by rw [hs y hy,hc',zero_mul])
  intro y hy
  exact Finset.mem_filter.mpr ⟨hgs hy,(mul_eq_zero.mp
    ((hs _ (hgs hy)).symm.trans (hw0 y hy))).resolve_left hc'⟩

theorem matching (hτ : A.Reflection F τ)
    (hc : A.model.Cover) (hr : A.Reached S) (hf : A.MaxFace F S) :
    A.Matches F S := by
  intro x hx
  obtain ⟨a,ha,v,hv,hmin,hmax⟩ := hτ.paired_extrema hc hr hf hx
  have zero (u : Func L) (hu : u ∈ A.V) (hb : ∀ z ∈ S, u z = 0 ∨ u z = 1)
      (ht : Varies (S \ F) u) (hz : u x = 0) : u a = 0 := by
    obtain ⟨h1,hm⟩ := hτ.varying_zero hc hr hf hx hu hb ht hz
    obtain ⟨z,hz',he⟩ := hc (show A.model.facet (S.filter fun i => u i = 0) S
      from ⟨hr,hm⟩) v hv a (Finset.mem_sdiff.mp ha).1 _ (hf.1.1 (hτ.mem x hx))
    obtain ⟨hs,hz''⟩ := Finset.mem_filter.mp hz'
    rcases he with he | he
    · exact (hmin z hs he) ▸ hz''
    have hh := hmax z hs he
    rw [hh,h1] at hz''
    exact (one_ne_zero hz'').elim
  refine ⟨a,ha,?_⟩
  intro u hu hb ht
  rcases hb x (hf.1.1 hx) with hz | hz
  · exact hz.trans (zero u hu hb ht hz).symm
  have ht' : Varies (S \ F) (1-u) := by
    obtain ⟨i,hi,j,hj,hn⟩ := ht
    exact ⟨i,hi,j,hj,by simpa using hn⟩
  have h := zero (1-u) (A.V.sub_mem A.unit hu) (by
    intro z hs
    rcases hb z hs with hh | hh <;> simp [hh]) ht' (by simp [hz])
  simp only [Pi.sub_apply,Pi.one_apply] at h
  linarith

#print axioms paired_extrema
#print axioms varying_zero
#print axioms matching
end Reflection
end Winter.Cloud

namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P S F : Finset E} {c : E}

/-- Center symmetry of the actual hull induces a permutation of its true
vertices with the required identity for all affine values. -/
theorem reflection_of_central (hf : F ⊆ vertices P)
    (hs : ∀ x ∈ convexHull ℝ (F : Set E), c + c - x ∈ convexHull ℝ (F : Set E)) :
    (polytope P).Reflection F (fun x => c + c - x) := by
  let e := AffineEquiv.pointReflection ℝ c
  have he (x : E) : e x = c+c-x := by
    change c-x+c = _
    abel
  let K := convexHull ℝ (F : Set E)
  have heK (x) (hx : x ∈ K) : e x ∈ K := by rw [he]; exact hs x hx
  have hsub : K ⊆ convexHull ℝ (P : Set E) := by
    rw [← vertices_hull P]
    exact convexHull_mono (Finset.coe_subset.mpr hf)
  constructor
  · intro x hx
    have hxe := mem_extremePoints_iff_left.mp (mem_vertices.mp (hf hx))
    have hx' : x ∈ K := subset_convexHull ℝ _ hx
    rw [← he]
    suffices H : e x ∈ K.extremePoints ℝ from extremePoints_convexHull_subset H
    refine mem_extremePoints_iff_left.mpr ⟨heK _ hx',?_⟩
    intro y hy z hz h
    have h' : e (e x) ∈ openSegment ℝ (e y) (e z) := by
      change e (e x) ∈ openSegment ℝ (e.toAffineMap y) (e.toAffineMap z)
      rw [← image_openSegment ℝ e.toAffineMap y z]
      exact ⟨e x,h,rfl⟩
    have hi : e (e x) = x := AffineEquiv.pointReflection_involutive ℝ c x
    rw [hi] at h'
    exact e.injective ((hxe.2 _ (hsub (heK _ hy)) _ (hsub (heK _ hz)) h').trans hi.symm)
  · intro x _
    abel
  rintro u ⟨l,b,h⟩ x _ y _
  simp only [h,map_sub,map_add]
  ring

theorem central_facet_matching (hc : (polytope P).model.Cover)
    (hr : (polytope P).Reached S) (hf : (polytope P).MaxFace F S)
    (hs : ∀ x ∈ convexHull ℝ (F : Set E), c + c - x ∈ convexHull ℝ (F : Set E)) :
    (polytope P).Matches F S :=
  (reflection_of_central (P := P) (hf.1.1.trans ((polytope P).inside hr)) hs).matching hc hr hf

/-- Central facet suffices for the induction step, including in a
lower-dimensional face of the original polytope. -/
theorem central_facet [FiniteDimensional ℝ E] (hc : (polytope P).model.Cover)
    (hr : (polytope P).Reached S) (hf : (polytope P).MaxFace F S)
    (hs : ∀ x ∈ convexHull ℝ (F : Set E), c + c - x ∈ convexHull ℝ (F : Set E))
    (ih : ∀ G, IsExposed ℝ (convexHull ℝ (S : Set E)) G → G.Nonempty →
      G ⊂ convexHull ℝ (S : Set E) → HannerFace G) :
    HannerFace (convexHull ℝ (S : Set E)) :=
  (central_facet_matching hc hr hf hs).hannerFace_of_proper hc hr hf ih

#print axioms reflection_of_central
#print axioms central_facet_matching
#print axioms central_facet

/-- The actual exposed facet formulation. In particular, the input list P
may contain redundant generators. -/
theorem central_exposed_facet [FiniteDimensional ℝ E] {K B : Set E}
    (hP : K = convexHull ℝ (P : Set E)) (hc : ExtendsEffects K)
    (hf : IsExposed ℝ K B) (hn : B.Nonempty) (hp : B ⊂ K)
    (hm : ∀ G, IsExposed ℝ K G → B ⊆ G → G ⊂ K → G ⊆ B)
    (hs : ∀ x ∈ B, c + c - x ∈ B)
    (ih : ∀ G, IsExposed ℝ K G → G.Nonempty → G ⊂ K → HannerFace G) :
    HannerFace K := by
  subst K
  have hcov : (polytope P).model.Cover := (cover_iff_extendsEffects P).mpr hc
  rw [← vertices_hull P] at hf hp hm ih ⊢
  let F := (vertices P).filter (· ∈ B)
  have he := cloud_ex_of_exposed P hf hn
  have hb : convexHull ℝ (F : Set E) = B := exposed_hull hf
  have hmax : (polytope P).MaxFace F (vertices P) := by
    refine ⟨he,⟨he.1,?_⟩,?_⟩
    · intro hi
      exact hp.2 ((convexHull_mono (Finset.coe_subset.mpr hi)).trans hb.subset)
    intro G hg hfg hgp
    have hbg : B ⊆ convexHull ℝ (G : Set E) := by
      rw [← hb]
      exact convexHull_mono (Finset.coe_subset.mpr hfg)
    have hgb := hm _ (exposed_of_cloud_ex hg) hbg (hg.strict_hull hgp.2)
    exact fun x hx => Finset.mem_filter.mpr ⟨hg.1 hx,hgb (subset_convexHull ℝ _ hx)⟩
  exact central_facet (c := c) hcov .root hmax (by rw [hb]; exact hs) ih

#print axioms central_exposed_facet
end Winter
