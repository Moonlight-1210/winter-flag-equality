import WinterPolarBridge
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
The mixed-facet obstruction. A strict width loss in one factor excludes
a bottom intersection of codimension ≥ 2 in any mixed face of the other.
The initial bodies and their exposed faces need not be full-dimensional.
-/

noncomputable section
open Set Module Winter WinterPolar
namespace WinterSlices

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K Q L : Set (ℝ × E)} {T : Set (ℝ × F)}

/-- A compact convex hull supported on the two layers, with both present. -/
structure Layered (K : Set (ℝ × E)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  both : mixed K
  generate : K ⊆ layers (cut K 0) (cut K 1)

theorem layered_hull (S : Finset (ℝ × E))
    (hb : ∀ p ∈ S, p.1 = 0 ∨ p.1 = 1)
    (hm : mixed (convexHull ℝ (S : Set (ℝ × E)))) :
    Layered (convexHull ℝ (S : Set (ℝ × E))) := by
  refine ⟨S.finite_toSet.isCompact_convexHull ℝ,convex_convexHull ℝ _,hm,?_⟩
  apply convexHull_mono
  rintro ⟨t,x⟩ hp
  have he : t = 0 ∨ t = 1 := hb _ hp
  rcases he with rfl|rfl
  · exact Or.inl ⟨rfl,subset_convexHull ℝ _ hp⟩
  · exact Or.inr ⟨rfl,subset_convexHull ℝ _ hp⟩

theorem Layered.cut_compact (h : Layered K) (t : ℝ) : IsCompact (cut K t) := by
  have he : cut K t = Prod.snd '' (K ∩ {p | p.1 = t}) := by
    ext x
    constructor
    · exact fun hx => ⟨(t,x),⟨hx,rfl⟩,rfl⟩
    · rintro ⟨⟨s,y⟩,⟨hy,hs⟩,rfl⟩
      change s = t at hs
      subst s
      exact hy
  rw [he]
  exact (h.compact.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

theorem Layered.cut_convex (h : Layered K) (t : ℝ) : Convex ℝ (cut K t) := by
  intro x hx y hy a b ha hb hab
  have hm := h.convex (show (t,x) ∈ K from hx) (show (t,y) ∈ K from hy) ha hb hab
  have ht : a • t + b • t = t := by rw [smul_eq_mul,smul_eq_mul,← add_mul,hab,one_mul]
  change (t,a • x + b • y) ∈ K
  simpa only [Prod.smul_mk,Prod.mk_add_mk,ht] using hm

/-- Interior points have a simultaneous endpoint decomposition. -/
theorem Layered.decompose (h : Layered K) {t : ℝ} {x : E} (hx : (t,x) ∈ K) :
    t ∈ Icc (0:ℝ) 1 ∧
    ∃ a ∈ cut K 0, ∃ b ∈ cut K 1, (1-t) • a + t • b = x := by
  have hh := h.generate hx
  have ht : t ∈ Icc (0:ℝ) 1 := by
    have he : layers (cut K 0) (cut K 1) ⊆ (Icc (0:ℝ) 1) ×ˢ (univ : Set E) := by
      apply convexHull_min _ ((convex_Icc _ _).prod (convex_univ))
      rintro ⟨s,y⟩ (⟨hs,_⟩|⟨hs,_⟩)
      · change s = 0 at hs
        exact ⟨hs.symm ▸ left_mem_Icc.mpr zero_le_one,mem_univ _⟩
      · change s = 1 at hs
        exact ⟨hs.symm ▸ right_mem_Icc.mpr zero_le_one,mem_univ _⟩
    exact (he hh).1
  refine ⟨ht,?_⟩
  change x ∈ cut (layers (cut K 0) (cut K 1)) t at hh
  rw [cut_layers (h.cut_convex 0) (h.cut_convex 1) h.both.1 h.both.2 ht] at hh
  exact hh

theorem Layered.face (h : Layered K) (he : IsExposed ℝ K Q) (hm : mixed Q) :
    Layered Q := by
  refine ⟨he.isCompact h.compact,he.convex h.convex,hm,?_⟩
  rintro ⟨t,x⟩ hx
  obtain ⟨ht,a,ha,b,hb,heq⟩ := h.decompose (he.subset hx)
  rcases ht.1.eq_or_lt with hz|hp
  · subst t
    exact subset_convexHull ℝ _ (Or.inl ⟨rfl,hx⟩)
  rcases ht.2.eq_or_lt with hz|hl
  · subst t
    exact subset_convexHull ℝ _ (Or.inr ⟨rfl,hx⟩)
  have he' : (1-t) • ((0:ℝ),a) + t • ((1:ℝ),b) = (t,x) :=
    Prod.ext (by simp) heq
  have ho : (t,x) ∈ openSegment ℝ (0,a) (1,b) :=
    ⟨1-t,t,sub_pos.mpr hl,hp,by ring,he'⟩
  have ha' : ((0:ℝ),a) ∈ Q :=
    he.isExtreme.left_mem_of_mem_openSegment ha hb hx ho
  have hb' : ((1:ℝ),b) ∈ Q :=
    he.isExtreme.left_mem_of_mem_openSegment hb ha hx (by rwa [openSegment_symm])
  rw [← he']
  exact (convex_convexHull ℝ (({0} ×ˢ cut Q 0) ∪ ({1} ×ˢ cut Q 1))) (x := (0,a)) (y := (1,b))
    (subset_convexHull ℝ _ (Or.inl ⟨rfl,ha'⟩))
    (subset_convexHull ℝ _ (Or.inr ⟨rfl,hb'⟩)) (sub_nonneg.mpr ht.2) ht.1
    (by ring : 1-t+t = 1)

variable [FiniteDimensional ℝ E]

private theorem outside_direction {A : Set E} {p : E} (hp : p ∈ A) (M : Submodule ℝ E)
    (hr : finrank ℝ M < adim A) : ∃ q ∈ A, q-p ∉ M := by
  by_contra! hn
  have h : vectorSpan ℝ A ≤ M := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp,Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    exact hn x hx
  exact hr.not_ge (Submodule.finrank_mono h)

/-- Codimension two suffices for a separating objective, without selecting
facet normals or perturbing to a generic direction. -/
theorem rank_separator {A B : Set E} (hs : B ⊆ A) (hn : B.Nonempty)
    (hr : adim B + 1 < adim A) :
    ∃ u : E →L[ℝ] ℝ, ∃ k : ℝ, (∀ z ∈ B, u z = k) ∧
      (∃ x ∈ A, u x < k) ∧ (∃ y ∈ A, k < u y) := by
  obtain ⟨p,hp⟩ := hn
  let M := vectorSpan ℝ B
  obtain ⟨x,hx,hx'⟩ := outside_direction (hs hp) M
    ((Nat.lt_succ_self _).trans hr)
  let N := M ⊔ Submodule.span ℝ {x-p}
  obtain ⟨y,hy,hy'⟩ := outside_direction (hs hp) N
    (by unfold N; rw [Submodule.finrank_sup_span_singleton hx']; exact hr)
  obtain ⟨f,hf,hf'⟩ := LinearMap.exists_extend_of_notMem (0 : M →ₗ[ℝ] ℝ) hx' (-1)
  obtain ⟨g,hg,hg'⟩ := LinearMap.exists_extend_of_notMem (f.comp N.subtype) hy' 1
  have agree (z : E) (hz : z ∈ N) : g z = f z := LinearMap.congr_fun hg ⟨z,hz⟩
  refine ⟨g.toContinuousLinearMap,g p,?_,⟨x,hx,?_⟩,⟨y,hy,?_⟩⟩
  · intro z hz
    have hm : z-p ∈ M := vsub_mem_vectorSpan ℝ hz hp
    have h0 : f (z-p) = 0 := LinearMap.congr_fun hf ⟨z-p,hm⟩
    exact sub_eq_zero.mp ((map_sub g z p).symm.trans
      ((agree _ ((show M ≤ N from le_sup_left) hm)).trans h0))
  · have he : x-p ∈ N := (show Submodule.span ℝ {x-p} ≤ N from le_sup_right)
      (Submodule.subset_span rfl)
    have hgx := (agree _ he).trans hf'
    rw [map_sub] at hgx
    change g x < g p
    linarith
  · rw [map_sub] at hg'
    change g p < g y
    linarith

def width (A : Set E) (u : E →L[ℝ] ℝ) := sSup (u '' A) - sInf (u '' A)

omit [FiniteDimensional ℝ E] in
private theorem range_bounds {A : Set E} (hk : IsCompact A) (hn : A.Nonempty)
    (u : E →L[ℝ] ℝ) :
    ∃ l h : ℝ, width A u = h-l ∧ l ≤ h ∧
      (∃ a ∈ A, u a = l) ∧ (∃ b ∈ A, u b = h) ∧ ∀ x ∈ A, u x ∈ Icc l h := by
  have hs := hk.image u.continuous
  have ht := hn.image u
  exact ⟨_,_,rfl,csInf_le hs.bddBelow (hs.sSup_mem ht),
    hs.sInf_mem ht,hs.sSup_mem ht,fun _ hx =>
      ⟨csInf_le hs.bddBelow (mem_image_of_mem u hx),le_csSup hs.bddAbove (mem_image_of_mem u hx)⟩⟩

omit [FiniteDimensional ℝ E] in
private theorem sync_between (hK : Layered K) (hT : Layered T)
    (f : ℝ × E × F →L[ℝ] ℝ) (l h : ℝ)
    (hb : ∀ x ∈ cut K 0, ∀ y ∈ cut T 0, f (0,x,y) ∈ Icc l h)
    (ht : ∀ x ∈ cut K 1, ∀ y ∈ cut T 1, f (1,x,y) ∈ Icc l h) :
    ∀ p ∈ sync K T, f p ∈ Icc l h := by
  rintro ⟨t,x,y⟩ ⟨hx,hy⟩
  obtain ⟨hi,a,ha,b,hb',hxb⟩ := hK.decompose (t:=t) (x:=x) hx
  obtain ⟨_,c,hc,d,hd,hyd⟩ := hT.decompose (t:=t) (x:=y) hy
  have he : (1-t) • ((0:ℝ),a,c) + t • ((1:ℝ),b,d) = (t,x,y) :=
    Prod.ext (by simp) (Prod.ext hxb hyd)
  rw [← he,map_add,map_smul,map_smul]
  exact (convex_Icc l h) (hb a ha c hc) (ht b hb' d hd)
    (sub_nonneg.mpr hi.2) hi.1 (by ring)

/-- Explicit construction of a tilted objective. It traps the full lifted
facet between two bottom values, even when either top layer is a point. -/
theorem mixed_separator (hq : Layered Q) (hl : Layered L) (ht : Layered T)
    (hs : L ⊆ Q) (hm : adim (cut L 0) + 1 < adim (cut Q 0))
    (v : F →L[ℝ] ℝ) (hw : width (cut T 1) v < width (cut T 0) v) :
    ∃ f : ℝ × E × F →L[ℝ] ℝ, ∃ p ∈ sync Q T, ∃ q ∈ sync Q T,
      ∀ z ∈ sync L T, f p < f z ∧ f z < f q := by
  obtain ⟨u,k,hk,⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ :=
    rank_separator (show cut L 0 ⊆ cut Q 0 from fun _ h => hs h) hl.both.1 hm
  obtain ⟨r,s,_,hrs,_,_,hu⟩ := range_bounds (hq.cut_compact 1) hq.both.2 u
  obtain ⟨l,h,h0,_,⟨c,hc,hc'⟩,⟨d,hd,hd'⟩,hv⟩ :=
    range_bounds (ht.cut_compact 0) ht.both.1 v
  obtain ⟨m,n,h1,_,_,_,hv'⟩ := range_bounds (ht.cut_compact 1) ht.both.2 v
  rw [h0,h1] at hw
  let M := (s-r+1) / ((h-l)-(n-m))
  have hM : 0 < M := div_pos (by linarith) (sub_pos.mpr hw)
  have hMe : M*((h-l)-(n-m)) = s-r+1 := div_mul_cancel₀ _ (sub_pos.mpr hw).ne'
  let α := k + M*l - r - M*m
  let f : ℝ × E × F →L[ℝ] ℝ :=
    (α • ContinuousLinearMap.id ℝ ℝ).coprod (u.coprod (M • v))
  have f0 (x y) : f (0,x,y) = u x + M*v y := by
    change α*0 + (u x + M*v y) = _
    ring
  have f1 (x y) : f (1,x,y) = α + u x + M*v y := by
    change α*1 + (u x + M*v y) = _
    ring
  have hbot : ∀ x ∈ cut L 0, ∀ y ∈ cut T 0, f (0,x,y) ∈ Icc (k+M*l) (k+M*h) := by
    intro x hx y hy
    rw [f0,hk x hx]
    exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left (hv y hy).1 hM.le) _,
      add_le_add_right (mul_le_mul_of_nonneg_left (hv y hy).2 hM.le) _⟩
  have htop : ∀ x ∈ cut L 1, ∀ y ∈ cut T 1, f (1,x,y) ∈ Icc (k+M*l) (k+M*h) := by
    intro x hx y hy
    rw [f1]
    unfold α
    have hux := hu x (hs hx)
    constructor
    · linarith [hux.1,mul_le_mul_of_nonneg_left (hv' y hy).1 hM.le]
    · linarith [hux.2,mul_le_mul_of_nonneg_left (hv' y hy).2 hM.le]
  refine ⟨f,(0,a,c),⟨ha,hc⟩,(0,b,d),⟨hb,hd⟩,?_⟩
  intro z hz
  obtain ⟨low,high⟩ := sync_between hl ht f _ _ hbot htop z hz
  rw [f0,f0,hc',hd']
  constructor <;> linarith

variable [FiniteDimensional ℝ F]

/-- The obstruction is an actual facet obstruction, measured by an exposed
set of affine codimension one in the synchronized body. -/
theorem mixed_obstruction (hq : Layered Q) (ht : Layered T)
    (hf : facet Q L) (hl : mixed L)
    (hm : adim (cut L 0) + 1 < adim (cut Q 0))
    (v : F →L[ℝ] ℝ) (hw : width (cut T 1) v < width (cut T 0) v) :
    obstruction (sync Q T) := by
  have h := lift_facet hq.convex ht.convex hq.both hl ht.both hf
  exact ⟨sync L T,h.1,h.2.1,h.2.2,
    mixed_separator hq (hq.face hf.2.1 hl) ht hf.2.1.subset hm v hw⟩

/-- Hereditary version: Q can be any mixed exposed subface of K. The
ambient finite hull is only assumed to have the effect extension property
and to contain the initial synchronized product as an exposed face. -/
theorem mixed_face_bound {S : Finset (ℝ × E × F)}
    (he : ExtendsEffects (convexHull ℝ (S : Set (ℝ × E × F))))
    (hs : IsExposed ℝ (convexHull ℝ (S : Set (ℝ × E × F))) (sync K T))
    (hk : Layered K) (ht : Layered T)
    (hq : IsExposed ℝ K Q) (hmq : mixed Q) (hf : facet Q L) (hl : mixed L)
    (v : F →L[ℝ] ℝ) (hw : width (cut T 1) v < width (cut T 0) v) :
    adim (cut Q 0) ≤ adim (cut L 0) + 1 := by
  by_contra! hn
  have h := exposed_trans hs (lift_exposed hmq ht.both hq)
  exact no_obstruction ((cover_iff_extendsEffects S).mpr he) h
    (mixed_obstruction (hk.face hq hmq) ht hf hl hn v hw)

#print axioms layered_hull
#print axioms rank_separator
#print axioms mixed_separator
#print axioms mixed_obstruction
#print axioms mixed_face_bound
end WinterSlices

