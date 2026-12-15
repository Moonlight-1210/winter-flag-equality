import WinterRetract
import WinterMatches

/-!
The hereditary mixed-facet inequality forces matching of all binary
affine values that vary on top. This argument does not classify any
proper faces, and works without perturbations or generic choices.
-/

noncomputable section
open scoped Classical
open Set Module Winter
namespace WinterSlices

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

omit [FiniteDimensional ℝ D] in
theorem adim_hull (R : Set D) : adim (convexHull ℝ R) = adim R := by
  unfold adim
  rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan]

/-- Maximal proper exposed vertex subsets have affine codimension one. -/
theorem facet_of_maxFace {S I J : Finset D} (h : (polytope S).MaxFace I J) :
    facet (convexHull ℝ (J : Set D)) (convexHull ℝ (I : Set D)) := by
  have hn : (I : Set D).Nonempty := Finset.coe_nonempty.mpr h.1.2.1
  have hs : (I : Set D) ⊆ (J : Set D) := Finset.coe_subset.mpr h.1.1
  refine ⟨convexHull_nonempty_iff.mpr hn,exposed_of_cloud_ex h.1,?_⟩
  rw [adim_hull,adim_hull]
  apply le_antisymm
  · obtain ⟨_,⟨p,hp⟩,u,⟨l,c,hl⟩,hz,hu⟩ := h.1
    obtain ⟨q,hq,hq'⟩ := Finset.not_subset.mp h.2.1.2
    have hk : vectorSpan ℝ (I : Set D) ≤ LinearMap.ker l := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (show p ∈ (I : Set D) from hp),
        Submodule.span_le]
      rintro _ ⟨x,hx,rfl⟩
      change l (x-p) = 0
      rw [map_sub]
      linarith [hl x,hl p,hz p hp,hz x hx]
    apply Submodule.finrank_lt_finrank_of_lt
    refine ⟨vectorSpan_mono ℝ hs,?_⟩
    intro hle
    have he : l (q-p) = 0 := hk (hle (vsub_mem_vectorSpan ℝ hq (h.1.1 hp)))
    rw [map_sub] at he
    linarith [hl p,hl q,hz p hp,hu q hq hq']
  by_contra! hr
  obtain ⟨u,k,hk,⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := rank_separator hs hn hr
  let A := polytope S
  let f := fun x => u x-k
  have hf : f ∈ A.V := ⟨u.toLinearMap,-k,by simp [f,sub_eq_add_neg]⟩
  obtain ⟨c,hc⟩ := A.proportional h hf (fun x hx => sub_eq_zero.mpr (hk x hx))
  have hneg : c * A.slack I J x < 0 := (hc x hx) ▸ sub_neg.mpr hx'
  have hpos : 0 < c * A.slack I J y := (hc y hy) ▸ sub_pos.mpr hy'
  have hx0 := (A.sl h).2.2 x hx (fun hi => hx'.ne (hk x hi))
  have hy0 := (A.sl h).2.2 y hy (fun hi => hy'.ne (hk y hi).symm)
  rcases le_total 0 c with h|h
  · exact hneg.not_ge (mul_nonneg h hx0.le)
  exact hpos.not_ge (mul_nonpos_of_nonpos_of_nonneg h hy0.le)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def MixedBound (K : Set (ℝ × E)) : Prop :=
  ∀ {Q L : Set (ℝ × E)}, IsExposed ℝ K Q → mixed Q → facet Q L → mixed L →
    adim (cut Q 0) ≤ adim (cut L 0) + 1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem mixed.mono {Q K : Set (ℝ × E)} (h : mixed Q) (h' : Q ⊆ K) : mixed K :=
  ⟨h.1.mono (fun _ hq => h' hq),h.2.mono (fun _ hq => h' hq)⟩

local instance (priority := high) : DecidableEq (ℝ × E) := fun a b => Classical.propDecidable (a=b)

variable {S : Finset (ℝ × E)}
local notation "body" S => convexHull ℝ (S : Set (ℝ × E))

private theorem MixedBound.reached
    (h : MixedBound (body S)) (hS : adim (body S) ≤ adim (cut (body S) 0) + 1)
    (hn : (vertices S).Nonempty)
    {Q : Finset (ℝ × E)} (hr : (polytope S).Reached Q) (hm : mixed (body Q)) :
    adim (body Q) ≤ adim (cut (body Q) 0) + 1 := by
  induction hr with
  | root =>
    change adim (body (vertices S)) ≤ adim (cut (body (vertices S)) 0) + 1
    rwa [vertices_hull]
  | @step J I hr hf ih =>
    have hF := facet_of_maxFace hf
    have hm' := hm.mono hF.2.1.subset
    have hi := ih hm'
    have he : IsExposed ℝ (body S) (body J) := by
      rw [← vertices_hull S]
      exact exposed_of_cloud_ex ((Cloud.reached_iff_ex hn).mp hr)
    have hd := h he hm' hF hm
    have heq := hF.2.2
    omega

theorem MixedBound.rank
    (h : MixedBound (body S)) (hS : adim (body S) ≤ adim (cut (body S) 0) + 1)
    {Q : Set (ℝ × E)} (hq : IsExposed ℝ (body S) Q) (hm : mixed Q) :
    adim Q ≤ adim (cut Q 0) + 1 := by
  obtain ⟨x,hx⟩ := hm.1
  have hn : (vertices S).Nonempty := by
    rw [← Finset.coe_nonempty,← convexHull_nonempty_iff (𝕜:=ℝ),vertices_hull]
    exact ⟨(0,x),hq.subset hx⟩
  obtain ⟨hr,he⟩ := reached_exposed hq ⟨(0,x),hx⟩
  rw [← he] at hm ⊢
  exact h.reached hS hn hr hm

#print axioms facet_of_maxFace
#print axioms MixedBound.rank

def bottom (R : Finset (ℝ × E)) := R.filter (fun x => x.1 = 0)

omit [FiniteDimensional ℝ E] in
private theorem bottom_singleton {U : Finset (ℝ × E)} {x : ℝ × E}
    (hx : x ∈ U) (hx0 : x.1 = 0) (h0 : ∀ p ∈ U, 0 ≤ p.1)
    (hx' : ∀ p ∈ U, p.1 = 0 → p = x) :
    cut (body U) 0 = {x.2} := by
  let C := {p ∈ body U | p.1 = 0}
  have hp : (body U) ⊆ {p | 0 ≤ p.1} := convexHull_min (fun _ hp => h0 _ hp)
    (convex_halfSpace_ge (LinearMap.fst ℝ ℝ E).isLinear _)
  have hC : IsExposed ℝ (body U) C := by
    intro _
    refine ⟨-ContinuousLinearMap.fst ℝ ℝ E,?_⟩
    ext p
    constructor
    · rintro ⟨h,h'⟩
      refine ⟨h,fun y hy => ?_⟩
      change -y.1 ≤ -p.1
      rw [h']
      exact neg_le_neg (hp hy)
    rintro ⟨h,h'⟩
    have hh : -x.1 ≤ -p.1 := h' x (subset_convexHull ℝ _ hx)
    exact ⟨h,le_antisymm ((neg_le_neg_iff.mp hh).trans hx0.le) (hp h)⟩
  have hc : C ⊆ {x} := by
    rw [← exposed_hull hC]
    apply convexHull_min _ (convex_singleton x)
    intro p hp
    let _ : DecidablePred (fun x => x ∈ C) := fun a => Classical.propDecidable (a ∈ C)
    obtain ⟨hp,hpC⟩ := Finset.mem_filter.mp hp
    exact hx' p hp hpC.2
  ext y
  constructor
  · intro hy
    have he : ((0:ℝ),y) ∈ C := ⟨hy,rfl⟩
    exact congrArg Prod.snd (mem_singleton_iff.mp (hc he))
  rintro rfl
  change ((0:ℝ),x.2) ∈ body U
  rw [← hx0]
  exact subset_convexHull ℝ _ hx

private theorem one_top {Q : Set (ℝ × E)} {x a b : ℝ × E}
    (hx : x ∈ Q) (ha : a ∈ Q) (hb : b ∈ Q)
    (hx0 : x.1 = 0) (ha1 : a.1 = 1) (hb1 : b.1 = 1) (hr : adim Q ≤ 1) : a = b := by
  by_contra hn
  let V := Submodule.span ℝ {a-b}
  have hV : V ≤ vectorSpan ℝ Q := Submodule.span_le.mpr
    (singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ ha hb))
  have hlt : V < vectorSpan ℝ Q := by
    refine ⟨hV,?_⟩
    intro h
    have hm : V ≤ LinearMap.ker (LinearMap.fst ℝ ℝ E) := by
      apply Submodule.span_le.mpr
      rw [singleton_subset_iff]
      change a.1-b.1 = 0
      rw [ha1,hb1,sub_self]
    have h0 : a.1-x.1 = 0 := hm (h (vsub_mem_vectorSpan ℝ ha hx))
    linarith
  have he : finrank ℝ V < adim Q := Submodule.finrank_lt_finrank_of_lt hlt
  unfold V at he
  rw [finrank_span_singleton (sub_ne_zero.mpr hn)] at he
  exact he.not_ge hr

/-- A horizontal objective with one bottom maximizer has one top maximizer.
The objective may be supplied as any ambient affine function since a height
term is constant on each of the two individual layers. -/
theorem MixedBound.unique_top
    (h : MixedBound (body S)) (hS : adim (body S) ≤ adim (cut (body S) 0) + 1)
    (hl : ∀ p ∈ vertices S, p.1 = 0 ∨ p.1 = 1)
    {x a b : ℝ × E} (hx : x ∈ bottom (vertices S))
    (ha : a ∈ vertices S \ bottom (vertices S))
    (hb : b ∈ vertices S \ bottom (vertices S))
    {u : ℝ × E → ℝ} (hu : u ∈ affineSpace (ℝ × E))
    (hx' : ∀ y ∈ bottom (vertices S), y ≠ x → u y < u x)
    (ha' : ∀ y ∈ vertices S \ bottom (vertices S), u y ≤ u a)
    (hb' : u b = u a) : a = b := by
  let R := vertices S
  let w := fun p : ℝ × E => u x - u p + (u a-u x)*p.1
  obtain ⟨g,c,hg⟩ := hu
  have hw : w ∈ (polytope S).V := by
    refine ⟨-g + (u a-u x) • (LinearMap.fst ℝ ℝ E),u x-c,?_⟩
    intro p
    change u x-u p+(u a-u x)*p.1 = -g p+(u a-u x)*p.1+(u x-c)
    rw [hg p]
    ring
  have high (p) (hp : p ∈ R \ bottom R) : p.1 = 1 :=
    (hl _ (Finset.mem_sdiff.mp hp).1).resolve_left
      (fun h0 => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,h0⟩))
  obtain ⟨hxR,hx0⟩ := Finset.mem_filter.mp hx
  have hw0 : ∀ p ∈ R, 0 ≤ w p := by
    intro p hp
    by_cases h : p ∈ bottom R
    · have h0 := (Finset.mem_filter.mp h).2
      by_cases hn : p = x
      · simp [w,hn,hx0]
      simp only [w,h0,mul_zero,add_zero]
      exact (sub_pos.mpr (hx' p h hn)).le
    have hh := Finset.mem_sdiff.mpr ⟨hp,h⟩
    simp only [w,high p hh,mul_one]
    linarith [ha' p hh]
  let I := R.filter (fun p => w p = 0)
  have hwx : w x = 0 := by simp [w,hx0]
  have hi : (polytope S).Ex I R := (polytope S).zeros hw hw0 hxR hwx
  have hix : x ∈ I := Finset.mem_filter.mpr ⟨hxR,hwx⟩
  have hia : a ∈ I :=
    Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1,by simp [w,high a ha]⟩
  have hib : b ∈ I :=
    Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1,by simp [w,high b hb,hb']⟩
  have hI : IsExposed ℝ (body S) (body I) := by
    rw [← vertices_hull S]
    exact exposed_of_cloud_ex hi
  have hxB : x ∈ body I := subset_convexHull ℝ _ hix
  have haB : a ∈ body I := subset_convexHull ℝ _ hia
  have hbB : b ∈ body I := subset_convexHull ℝ _ hib
  have hm : mixed (body I) := by
    refine ⟨⟨x.2,?_⟩,⟨a.2,?_⟩⟩
    · change ((0:ℝ),x.2) ∈ body I
      rwa [← hx0]
    · change ((1:ℝ),a.2) ∈ body I
      rwa [← high a ha]
  have hs : cut (body I) 0 = {x.2} := by
    refine bottom_singleton hix hx0 ?_ ?_
    · intro p hp
      rcases hl p (hi.1 hp) with he|he <;> simp [he]
    intro p hp hp0
    by_contra hn
    have hh := hx' p (Finset.mem_filter.mpr ⟨hi.1 hp,hp0⟩) hn
    have hh' := (Finset.mem_filter.mp hp).2
    simp only [w,hp0,mul_zero,add_zero] at hh'
    linarith
  have hd := h.rank hS hI hm
  rw [hs] at hd
  apply one_top hxB haB hbB hx0 (high a ha) (high b hb)
  unfold adim at hd
  rw [vectorSpan_singleton] at hd
  simpa [adim] using hd

#print axioms MixedBound.unique_top

/-- Exact first tie. The original top maximizer has the same bit as x
whenever the bit varies at the top. -/
private theorem MixedBound.bit
    (h : MixedBound (body S)) (hS : adim (body S) ≤ adim (cut (body S) 0) + 1)
    (hl : ∀ p ∈ vertices S, p.1 = 0 ∨ p.1 = 1)
    {x a : ℝ × E} (hx : x ∈ bottom (vertices S))
    (ha : a ∈ vertices S \ bottom (vertices S))
    {u f : ℝ × E → ℝ} (hu : u ∈ affineSpace (ℝ × E))
    (hx' : ∀ y ∈ bottom (vertices S), y ≠ x → u y < u x)
    (ha' : ∀ y ∈ vertices S \ bottom (vertices S), u y ≤ u a)
    (hf : f ∈ affineSpace (ℝ × E))
    (hbit : ∀ z ∈ vertices S, f z = 0 ∨ f z = 1)
    (hx1 : f x = 1) (ha0 : f a = 0)
    (ht : ∃ b ∈ vertices S \ bottom (vertices S), f b = 1) : False := by
  let T := vertices S \ bottom (vertices S)
  obtain ⟨p,hp,hp'⟩ := ht
  obtain ⟨b,hb,hbest⟩ := (T.filter (fun q => f q = 1)).exists_max_image u
    ⟨p,Finset.mem_filter.mpr ⟨hp,hp'⟩⟩
  obtain ⟨hbT,hb1⟩ := Finset.mem_filter.mp hb
  let r := u a - u b
  have hr : 0 ≤ r := sub_nonneg.mpr (ha' b hbT)
  let w := u + r • f
  have hw : w ∈ affineSpace (ℝ × E) := (affineSpace _).add_mem hu
    ((affineSpace _).smul_mem r hf)
  have hwx : ∀ y ∈ bottom (vertices S), y ≠ x → w y < w x := by
    intro y hy hn
    have hfy : f y ≤ f x := by
      rw [hx1]
      rcases hbit y (Finset.mem_filter.mp hy).1 with he|he <;> simp [he]
    exact add_lt_add_of_lt_of_le (hx' y hy hn) (mul_le_mul_of_nonneg_left hfy hr)
  have hwa : ∀ y ∈ T, w y ≤ w a := by
    intro y hy
    change u y + r*f y ≤ u a + r*f a
    rw [ha0,mul_zero,add_zero]
    rcases hbit y (Finset.mem_sdiff.mp hy).1 with hh|hh
    · simpa [hh] using ha' y hy
    have hle := hbest y (Finset.mem_filter.mpr ⟨hy,hh⟩)
    rw [hh,mul_one]
    unfold r
    linarith
  have hwb : w b = w a := by
    change u b + r*f b = u a + r*f a
    rw [hb1,ha0]
    unfold r
    ring
  have he := h.unique_top hS hl hx ha hbT hw hwx hwa hwb
  exact zero_ne_one (ha0.symm.trans ((congrArg f he).trans hb1))

theorem MixedBound.matches
    (h : MixedBound (body S)) (hS : adim (body S) ≤ adim (cut (body S) 0) + 1)
    (hl : ∀ p ∈ vertices S, p.1 = 0 ∨ p.1 = 1)
    (ht : (vertices S \ bottom (vertices S)).Nonempty) :
    (polytope S).Matches (bottom (vertices S)) (vertices S) := by
  intro x hx
  obtain ⟨u,hu,hu0,hu'⟩ := vertex_exposed (Finset.mem_filter.mp hx).1
  let A := polytope S
  let T := vertices S \ bottom (vertices S)
  have hm : -u ∈ A.V := A.V.neg_mem hu
  have hmax : ∀ y ∈ bottom (vertices S), y ≠ x → (-u) y < (-u) x := by
    intro y hy hn
    exact neg_lt_neg (hu0 ▸ hu' y (Finset.mem_filter.mp hy).1 hn)
  obtain ⟨a,ha,ha'⟩ := T.exists_max_image (-u) ht
  refine ⟨a,ha,?_⟩
  rintro f hf hbit ⟨i,hi,j,hj,hne⟩
  have bits (k) (hk : k ∈ T) := hbit k (Finset.mem_sdiff.mp hk).1
  by_contra hn
  rcases hbit x (Finset.mem_filter.mp hx).1 with hx'|hx'
  · have ha1 := (bits a ha).resolve_left (fun he => hn (hx'.trans he.symm))
    let g := (1 : ℝ × E → ℝ) - f
    have hg : g ∈ A.V := A.V.sub_mem A.unit hf
    have hg' : ∀ z ∈ vertices S, g z = 0 ∨ g z = 1 := by
      intro z hz
      rcases hbit z hz with h|h <;> simp [g,h]
    refine h.bit hS hl hx ha hm hmax ha' hg hg' (by simp [g,hx']) (by simp [g,ha1]) ?_
    rcases bits i hi with hi'|hi'
    · exact ⟨i,hi,by simp [g,hi']⟩
    have hj0 := (bits j hj).resolve_right (fun h => hne (hi'.trans h.symm))
    exact ⟨j,hj,by simp [g,hj0]⟩
  have ha0 := (bits a ha).resolve_right (fun he => hn (hx'.trans he.symm))
  refine h.bit hS hl hx ha hm hmax ha' hf hbit hx' ha0 ?_
  rcases bits i hi with hi'|hi'
  · exact ⟨j,hj,(bits j hj).resolve_left (fun h => hne (hi'.trans h.symm))⟩
  exact ⟨i,hi,hi'⟩

#print axioms MixedBound.matches

omit [FiniteDimensional ℝ E] in
theorem Layered.heights (hk : Layered (body S)) :
    ∀ p ∈ vertices S, p.1 = 0 ∨ p.1 = 1 := by
  intro p hp
  have he : (body S) = layers (cut (body S) 0) (cut (body S) 1) := by
    refine Subset.antisymm hk.generate (convexHull_min ?_ hk.convex)
    rintro ⟨t,x⟩ (⟨ht,hx⟩|⟨ht,hx⟩)
    · change t = 0 at ht
      subst t
      exact hx
    change t = 1 at ht
    subst t
    exact hx
  have h := mem_vertices.mp hp
  rw [he] at h
  rcases extremePoints_convexHull_subset h with h|h
  · exact Or.inl h.1
  exact Or.inr h.1

omit [FiniteDimensional ℝ E] in
theorem Layered.bottom_hull (hk : Layered (body S)) :
    (body (bottom (vertices S))) = ({0} : Set ℝ) ×ˢ cut (body S) 0 := by
  let B := ({0} : Set ℝ) ×ˢ cut (body S) 0
  obtain ⟨x,hx⟩ := hk.both.1
  have hb : IsExposed ℝ (body S) B := by
    intro _
    refine ⟨-ContinuousLinearMap.fst ℝ ℝ E,?_⟩
    ext ⟨t,y⟩
    constructor
    · rintro ⟨ht,hy⟩
      change t = 0 at ht
      subst t
      refine ⟨hy,?_⟩
      rintro ⟨s,z⟩ hz
      exact neg_le_neg (hk.decompose hz).1.1
    rintro ⟨hy,h'⟩
    have hh : -(0:ℝ) ≤ -t := h' (0,x) hx
    have h0 := le_antisymm (neg_le_neg_iff.mp hh) (hk.decompose hy).1.1
    subst t
    exact ⟨rfl,hy⟩
  rw [← vertices_hull S] at hb
  have h := exposed_hull hb
  have h' : bottom (vertices S) =
      @Finset.filter _ (fun z => z ∈ B) (fun z => Classical.propDecidable (z ∈ B))
      (vertices S) := by
    let _ : DecidablePred (fun x => x ∈ B) := fun a => Classical.propDecidable (a ∈ B)
    ext ⟨t,y⟩
    rw [bottom,Finset.mem_filter,Finset.mem_filter]
    constructor
    · rintro ⟨hz,ht⟩
      change t = 0 at ht
      subst t
      exact ⟨hz,rfl,(mem_vertices.mp hz).1⟩
    exact fun hz => ⟨hz.1,hz.2.1⟩
  rw [h']
  exact h

theorem Layered.bottom_facet (hk : Layered (body S))
    (hv : vectorSpan ℝ (cut (body S) 0) = ⊤) :
    (polytope S).MaxFace (bottom (vertices S)) (vertices S) := by
  have hb : (bottom (vertices S)).Nonempty := by
    rw [← Finset.coe_nonempty,← convexHull_nonempty_iff (𝕜:=ℝ),hk.bottom_hull]
    exact (singleton_nonempty _).prod hk.both.1
  apply WinterPolar.maxFace_of_rank
  · refine ⟨Finset.filter_subset _ _,hb,Prod.fst,
      ⟨LinearMap.fst ℝ ℝ E,0,by simp⟩,fun z hz => (Finset.mem_filter.mp hz).2,?_⟩
    intro y hy hn
    have hy1 := (hk.heights y hy).resolve_left (fun h => hn (Finset.mem_filter.mpr ⟨hy,h⟩))
    exact hy1.symm ▸ zero_lt_one
  change adim (bottom (vertices S) : Set (ℝ × E)) + 1 = adim (vertices S : Set (ℝ × E))
  rw [← adim_hull,← adim_hull (vertices S : Set (ℝ × E)),vertices_hull,
      hk.bottom_hull,adim_prod (singleton_nonempty _) hk.both.1,
      full_rank_of_bottom hk.both hk.both.1 hv (Subset.refl _)]
  unfold adim
  rw [vectorSpan_singleton,hv]
  simp

theorem MixedBound.layered_matches
    (h : MixedBound (body S)) (hk : Layered (body S))
    (hv : vectorSpan ℝ (cut (body S) 0) = ⊤) :
    (polytope S).Matches (bottom (vertices S)) (vertices S) := by
  refine h.matches ?_ hk.heights (Finset.sdiff_nonempty.mpr (hk.bottom_facet hv).2.1.2)
  rw [full_rank_of_bottom hk.both hk.both.1 hv (Subset.refl _)]
  unfold adim
  rw [hv]
  simp

#print axioms Layered.bottom_facet
#print axioms MixedBound.layered_matches

end WinterSlices






