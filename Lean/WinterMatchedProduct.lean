import WinterMatches
import WinterHannerJoin

/-!
From matched binary coordinates to a geometric product. For a fixed top
vertex b take all vertices whose varying bits equal those at b. They form
an exposed face B. Every vertex of the full polytope is a sum x+y-b with
x in B and y in the top layer, and every such sum is again a vertex.
-/
noncomputable section
open Set Module AffineExtension
open scoped Classical Pointwise
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {F S T : Finset L}

def Varies (T : Finset L) (u : Func L) : Prop :=
  ∃ i ∈ T, ∃ j ∈ T, u i ≠ u j

def Aligned (A : Cloud L) (S T : Finset L) (x b : L) : Prop :=
  ∀ u ∈ A.V, (∀ z ∈ S, u z = 0 ∨ u z = 1) → Varies T u → u x = u b

def fibre (A : Cloud L) (S T : Finset L) (b : L) : Finset L :=
  S.filter fun x => A.Aligned S T x b

variable {x y a b : L}

theorem mem_fibre (hb : b ∈ S) : b ∈ A.fibre S T b :=
  Finset.mem_filter.mpr ⟨hb,fun _ _ _ _ => rfl⟩

theorem fibre_ex (A : Cloud L) (hb : b ∈ S) (T : Finset L) :
    A.Ex (A.fibre S T b) S := by
  let B := A.fibre S T b
  have aux : ∀ z ∈ S \ B, ∃ u ∈ A.V, (∀ x ∈ S, 0 ≤ u x) ∧
      (∀ x ∈ B, u x = 0) ∧ 0 < u z := by
    intro z hz
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hz
    have hh : ¬ A.Aligned S T z b := fun hi => hn (Finset.mem_filter.mpr ⟨hs,hi⟩)
    unfold Aligned at hh
    push Not at hh
    obtain ⟨u,hu,hbin,hvar,he⟩ := hh
    have he' (x) (hx : x ∈ B) : u x = u b :=
      (Finset.mem_filter.mp hx).2 u hu hbin hvar
    rcases hbin b hb with h | h
    · refine ⟨u,hu,?_,fun x hx => (he' x hx).trans h,?_⟩
      · intro x hx
        rcases hbin x hx with hi | hi <;> linarith
      rcases hbin z hs with hi | hi
      · exact (he (hi.trans h.symm)).elim
      linarith
    refine ⟨1-u,A.V.sub_mem A.unit hu,?_,fun x hx => by simp [he' x hx,h],?_⟩
    · intro x hx
      rcases hbin x hx with hi | hi <;> simp [hi]
    rcases hbin z hs with hi | hi
    · simp [hi]
    exact (he (hi.trans h.symm)).elim
  choose! u hu hp hz ht using aux
  refine ⟨Finset.filter_subset _ _,⟨b,mem_fibre hb⟩,
    ∑ i ∈ S \ B, u i,A.V.sum_mem hu,?_,?_⟩
  · intro x hx
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero (fun i hi => hz i hi x hx)
  intro x hx hn
  rw [Finset.sum_apply]
  have hxb : x ∈ S \ B := Finset.mem_sdiff.mpr ⟨hx,hn⟩
  exact Finset.sum_pos' (fun i hi => hp i hi x hx) ⟨x,hxb,ht x hxb⟩

/-- One binary pattern is taken from x, the other from y. Binary effects
on the whole configuration suffice to realize the resulting point. -/
theorem Aligned.rectangle (h : A.Aligned S T x a)
    (hc : A.model.Cover) (hr : A.Reached S) (hs : 1 < S.card)
    (ht : T ⊆ S) (hx : x ∈ S) (ha : a ∈ T) (hy : y ∈ T) :
    ∃ z ∈ A.fibre S T y, ∀ u ∈ A.V, u z = u x + u y - u a := by
  let w := A.ev S x + A.ev S y - A.ev S a
  have he (u) (hu : u ∈ A.V) : w (A.rep S u hu) = u x + u y - u a := by
    change (A.valAt S x (A.rep S u hu) + A.valAt S y (A.rep S u hu)) -
      A.valAt S a (A.rep S u hu) = _
    rw [at_rep hx,at_rep (ht hy),at_rep (ht ha)]
  have h1 : A.bitForm S (A.fullBit S) w = 1 := by
    change w (A.rep S 1 A.unit) = 1
    rw [he]
    simp
  have bits (j : A.Bit S) : A.bitForm S j w = 0 ∨ A.bitForm S j w = 1 := by
    obtain ⟨u,hu,heq⟩ := has_rep j.val
    have hb (z) (hz : z ∈ S) : u z = 0 ∨ u z = 1 := by
      simpa only [← heq,at_rep hz] using j.property z hz
    change w j.val = 0 ∨ w j.val = 1
    rw [← heq,he]
    by_cases hv : Varies T u
    · rw [h u hu hb hv,add_sub_cancel_left]
      exact hb y (ht hy)
    have he' : u y = u a := by_contra fun hn => hv ⟨y,hy,a,ha,hn⟩
    rw [he',add_sub_cancel_right]
    exact hb x hx
  obtain ⟨z,hz,hz'⟩ := ((bit_presentation hc hr hs).realize h1 bits).1
  have hem (u) (hu : u ∈ A.V) : u z = u x + u y - u a := by
    rw [← he u hu,← hz',ev_apply,at_rep hz]
  refine ⟨z,Finset.mem_filter.mpr ⟨hz,?_⟩,hem⟩
  intro u hu hb hv
  rw [hem u hu,h u hu hb hv,add_sub_cancel_left]

theorem unique_fibre (hc : A.model.Cover) (hr : A.Reached S) (hs : 1 < S.card)
    (ht : T ⊆ S) (hb : b ∈ T) (hy : y ∈ T) (hf : y ∈ A.fibre S T b) : y = b := by
  have he : A.ev S y = A.ev S b := by
    apply (bit_presentation hc hr hs).separates
    intro j
    obtain ⟨u,hu,heq⟩ := has_rep j.val
    have hbit (z) (hz : z ∈ S) : u z = 0 ∨ u z = 1 := by
      simpa only [← heq,at_rep hz] using j.property z hz
    change A.valAt S y j.val = A.valAt S b j.val
    rw [← heq,at_rep (ht hy),at_rep (ht hb)]
    by_contra hn
    exact hn ((Finset.mem_filter.mp hf).2 u hu hbit ⟨y,hy,b,hb,hn⟩)
  by_contra hn
  exact separates hr y (ht hy) b (ht hb) hn (LinearMap.ext fun u =>
    congrArg (fun z : StrongDual ℝ (A.Space S) => z u) he)

end Winter.Cloud

namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P S F T : Finset E} {x y b a : E}

private theorem diff_vanish {K : Set E} {u : E → ℝ} (hu : u ∈ affineSpace E)
    (hb : b ∈ K) (he : ∀ x ∈ K, u x = u b) {d : E} (hd : d ∈ vectorSpan ℝ K) :
    u d = u 0 := by
  obtain ⟨l,c,hl⟩ := hu
  have hh : vectorSpan ℝ K ≤ l.ker := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hb,Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    change l (x-b) = 0
    rw [map_sub]
    linarith [hl x,hl b,he x hx]
  rw [hl,hl,map_zero,show l d = 0 from hh hd]

namespace Cloud

/-- A direction common to the two factors is annihilated by every binary
coordinate, and hence by every linear function. -/
theorem fibre_disjoint (hc : (polytope P).model.Cover) (hr : (polytope P).Reached S)
    (hs : 1 < S.card) (ht : T ⊆ S) (hb : b ∈ T) :
    Disjoint (vectorSpan ℝ (convexHull ℝ ((polytope P).fibre S T b : Set E)))
      (vectorSpan ℝ (convexHull ℝ (T : Set E))) := by
  let A := polytope P
  let B := A.fibre S T b
  rw [← direction_affineSpan,← direction_affineSpan ℝ (convexHull ℝ (T : Set E)),
    affineSpan_convexHull,affineSpan_convexHull,direction_affineSpan,direction_affineSpan,
    Submodule.disjoint_def]
  intro d hd hd'
  have eq : A.probe S d = A.probe S 0 := by
    apply (bit_presentation hc hr hs).separates
    intro j
    let u := (A.prolong S j.val).val
    have hu : u ∈ affineSpace E := (A.prolong S j.val).property
    have hbin (z) (hz : z ∈ S) : u z = 0 ∨ u z = 1 := by
      unfold u
      rw [prolong_val _ _ _ _ hz]
      exact j.property z hz
    change u d = u 0
    by_cases hv : Varies T u
    · exact diff_vanish (K := (B : Set E)) hu (mem_fibre (ht hb))
        (fun x hx => (Finset.mem_filter.mp hx).2 u hu hbin hv) hd
    exact diff_vanish (K := (T : Set E)) hu hb
      (fun x hx => by_contra fun hn => hv ⟨x,hx,b,hb,hn⟩) hd'
  by_contra hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ hn
  have hl' : (fun z => l z) ∈ A.V := ⟨l,0,by simp⟩
  let v := A.rep S _ hl'
  let u := (A.prolong S v).val
  have hz (x) (hx : x ∈ T) : u x = l x := by
    unfold u v
    rw [prolong_val _ _ _ _ (ht hx),at_rep (ht hx)]
  have he : u d = u 0 := congrArg (fun z : StrongDual ℝ (A.Space S) => z v) eq
  have hi := diff_vanish (K := (T : Set E)) (u := u - (fun x => l x))
    ((affineSpace E).sub_mem (A.prolong S v).property hl') hb
    (fun x hx => by simp [hz x hx,hz b hb]) hd'
  simp only [Pi.sub_apply,map_zero,hl,he] at hi
  linarith

theorem Aligned.rectangle_point (h : (polytope P).Aligned S T x a)
    (hc : (polytope P).model.Cover) (hr : (polytope P).Reached S)
    (hs : 1 < S.card) (ht : T ⊆ S) (hx : x ∈ S) (ha : a ∈ T) (hy : y ∈ T) :
    x+y-a ∈ (polytope P).fibre S T y := by
  obtain ⟨z,hz,he⟩ := h.rectangle hc hr hs ht hx ha hy
  suffices h' : x+y-a = z by rw [h']; exact hz
  by_contra hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.mpr hn)
  have hi := he (fun x => l x) ⟨l,0,by simp⟩
  rw [map_sub,map_sub,map_add] at hl
  linarith

theorem Matches.vertices_sum (hm : (polytope P).Matches F S)
    (hc : (polytope P).model.Cover) (hr : (polytope P).Reached S)
    (hs : 1 < S.card) (hb : b ∈ S \ F) :
    ((polytope P).fibre S (S \ F) b : Set E) + (↑(S \ F) : Set E) =
      (fun z => b + z) '' (S : Set E) := by
  let T := S \ F
  let A := polytope P
  have ht : T ⊆ S := Finset.sdiff_subset
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
    have h : A.Aligned S T x b := hx'
    exact ⟨x+y-b,(Finset.mem_filter.mp
      (h.rectangle_point hc hr hs ht hx hb hy)).1,by change b+(x+y-b) = x+y; abel⟩
  rintro ⟨x,hx,rfl⟩
  by_cases hf : x ∈ F
  · obtain ⟨a,ha,he⟩ := hm x hf
    have h : A.Aligned S T x a := he
    exact mem_add.mpr ⟨x+b-a,h.rectangle_point hc hr hs ht hx ha hb,a,ha,
      by change x+b-a+a = b+x; abel⟩
  exact mem_add.mpr ⟨b,mem_fibre (ht hb),x,Finset.mem_sdiff.mpr ⟨hx,hf⟩,rfl⟩

theorem Matches.hull_sum (hm : (polytope P).Matches F S)
    (hc : (polytope P).model.Cover) (hr : (polytope P).Reached S)
    (hs : 1 < S.card) (hb : b ∈ S \ F) :
    convexHull ℝ ((polytope P).fibre S (S \ F) b : Set E) +
      convexHull ℝ (↑(S \ F) : Set E) =
      (AffineEquiv.constVAdd ℝ E b) '' convexHull ℝ (S : Set E) := by
  rw [← convexHull_add,hm.vertices_sum hc hr hs hb]
  exact ((AffineEquiv.constVAdd ℝ E b).toAffineMap.image_convexHull _).symm

theorem top_ex {L : Type*} {A : Cloud L} {F S : Finset L}
    (hc : A.model.Cover) (hr : A.Reached S) (hf : A.MaxFace F S) :
    A.Ex (S \ F) S := by
  obtain ⟨t,ht,h0,h1⟩ := height_one hc hr hf
  refine ⟨Finset.sdiff_subset,Finset.sdiff_nonempty.mpr hf.2.1.2,
    1-t,A.V.sub_mem A.unit ht,?_,?_⟩
  · intro x hx
    simp [show t x = 1 from h1 ⟨x,Finset.mem_sdiff.mp hx⟩]
  intro x hx hn
  have h : x ∈ F := by_contra fun hh => hn (Finset.mem_sdiff.mpr ⟨hx,hh⟩)
  simp [h0 _ h]

theorem top_detaches {L : Type*} {A : Cloud L} {F S : Finset L} {b : L}
    (hc : A.model.Cover) (hr : A.Reached S) (hf : A.MaxFace F S)
    (hb : b ∈ S \ F) (hs : ∀ x ∈ S \ F, x = b) : A.Detaches (S \ F) S := by
  obtain ⟨t,ht,h0,h1⟩ := height_one hc hr hf
  obtain ⟨a,ha⟩ := hf.1.2.1
  refine ⟨⟨b,hb⟩,⟨Finset.sdiff_subset,fun h =>
    (Finset.mem_sdiff.mp (h (hf.1.1 ha))).2 ha⟩,?_⟩
  intro u hu
  refine ⟨u b • t,A.V.smul_mem _ ht,?_⟩
  intro z hz
  by_cases h : z ∈ F
  · simp [h0 _ h,h]
  have he := hs z (Finset.mem_sdiff.mpr ⟨hz,h⟩)
  rw [if_pos (Finset.mem_sdiff.mpr ⟨hz,h⟩),Pi.smul_apply,smul_eq_mul,
    show t z = 1 from h1 ⟨z,hz,h⟩,mul_one,he]

/-- Product or pyramid, with the two factors proved to be exposed faces
of the original hull. The top singleton case is a genuine join. -/
theorem Matches.hannerFace_of_proper [FiniteDimensional ℝ E]
    (hm : (polytope P).Matches F S)
    (hc : (polytope P).model.Cover) (hr : (polytope P).Reached S)
    (hf : (polytope P).MaxFace F S)
    (ih : ∀ G, IsExposed ℝ (convexHull ℝ (S : Set E)) G → G.Nonempty →
      G ⊂ convexHull ℝ (S : Set E) → HannerFace G) :
    HannerFace (convexHull ℝ (S : Set E)) := by
  let A := polytope P
  let T := S \ F
  obtain ⟨b,hb⟩ := Finset.sdiff_nonempty.mpr hf.2.1.2
  by_cases one : ∀ x ∈ T, x = b
  · exact (top_detaches hc hr hf hb one).hannerFace_of_proper ih
  obtain ⟨x,hx⟩ := hf.1.2.1
  have ht : T ⊆ S := Finset.sdiff_subset
  have hs : 1 < S.card := Finset.one_lt_card.mpr
    ⟨x,hf.1.1 hx,b,ht hb,fun he => (Finset.mem_sdiff.mp hb).2 (he ▸ hx)⟩
  have left := A.fibre_ex (ht hb) T
  have right := top_ex hc hr hf
  have hleft : ¬S ⊆ A.fibre S T b :=
    fun h => one (fun y hy => unique_fibre hc hr hs ht hb hy (h (ht hy)))
  have hright : ¬S ⊆ T := fun h => (Finset.mem_sdiff.mp (h (hf.1.1 hx))).2 hx
  have l := ih _ (exposed_of_cloud_ex left) (Finset.coe_nonempty.mpr left.2.1).convexHull
    (left.strict_hull hleft)
  have r := ih _ (exposed_of_cloud_ex right) (Finset.coe_nonempty.mpr right.2.1).convexHull
    (right.strict_hull hright)
  have hprod := l.sum r (fibre_disjoint hc hr hs ht hb)
  rw [hm.hull_sum hc hr hs hb] at hprod
  let e := AffineEquiv.constVAdd ℝ E b
  have hi := hprod.affine_image e.symm.toAffineMap e.toAffineMap (fun z _ => e.apply_symm_apply z)
  change HannerFace (e.symm '' (e '' convexHull ℝ (S : Set E))) at hi
  rw [image_image] at hi
  simpa using hi

#print axioms fibre_ex
#print axioms Aligned.rectangle
#print axioms Matches.vertices_sum
#print axioms fibre_disjoint
#print axioms Matches.hannerFace_of_proper
end Cloud
end Winter
