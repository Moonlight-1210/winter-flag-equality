import WinterDecompose

/-! A centrally symmetric Hanner face is a translate of a Hanner
polytope. No global injectivity of an ambient change of coordinates
is required. -/
noncomputable section
open Set Module WinterPolar
open scoped Classical Pointwise
namespace Winter
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {P Q F K : Set E} {c : E}

namespace Hanner

private theorem embed_pair {f : E →ₗ[ℝ] D}
    (hi : InjOn f (Submodule.span ℝ K : Set E))
    (hp : P ⊆ K) (hq : Q ⊆ K)
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q)) :
    Disjoint (Submodule.span ℝ (f '' P)) (Submodule.span ℝ (f '' Q)) := by
  rw [← Submodule.map_span,← Submodule.map_span,Submodule.disjoint_def]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have eq := hi (Submodule.span_mono hp hx) (Submodule.span_mono hq hy) he.symm
  subst y
  rw [Submodule.disjoint_def.mp hd x hx hy,map_zero]

theorem linear_image_on [FiniteDimensional ℝ E] (hp : Hanner P) (f : E →ₗ[ℝ] D)
    (hi : InjOn f (Submodule.span ℝ P : Set E)) : Hanner (f '' P) := by
  induction hp with
  | point => simpa using (Hanner.point (E := D))
  | segment x =>
    rw [f.image_convexHull,image_insert_eq,image_singleton,map_neg]
    exact Hanner.segment (f x)
  | @product A B ha hb hd ia ib =>
    have sa : A ⊆ A+B := subset_add_left A hb.central.zero
    have sb : B ⊆ A+B := by rw [add_comm]; exact subset_add_left B ha.central.zero
    rw [image_add]
    exact Hanner.product (ia (hi.mono (Submodule.span_mono sa)))
      (ib (hi.mono (Submodule.span_mono sb))) (embed_pair hi sa sb hd)
  | @free A B ha hb hd ia ib =>
    have sa : A ⊆ convexHull ℝ (A ∪ B) := subset_union_left.trans (subset_convexHull _ _)
    have sb : B ⊆ convexHull ℝ (A ∪ B) := subset_union_right.trans (subset_convexHull _ _)
    rw [f.image_convexHull,image_union]
    exact Hanner.free (ia (hi.mono (Submodule.span_mono sa)))
      (ib (hi.mono (Submodule.span_mono sb))) (embed_pair hi sa sb hd)

def shift (c : E) (K : Set E) : Set E := (fun x => x-c) '' K

private theorem shift_hull (c : E) (K : Set E) :
    shift c (convexHull ℝ K) = convexHull ℝ (shift c K) :=
  ((AffineMap.id ℝ E) - (AffineMap.const ℝ E c)).image_convexHull _

private theorem shift_pair {x y : E} (he : c+c-x = y) :
    Hanner (shift c (convexHull ℝ ({x,y} : Set E))) := by
  rw [shift_hull,shift,image_insert_eq,image_singleton]
  have h : y-c = -(x-c) := by rw [← he]; abel
  simp only [h]
  exact Hanner.segment _

private theorem shift_point {x : E} (he : c+c-x = x) :
    Hanner (shift c ({x} : Set E)) := by
  simpa using (shift_pair he)

private theorem sum_split {A B : Set E}
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q))
    (ha : A ⊆ P) (hb : B ⊆ Q) (na : A.Nonempty) (nb : B.Nonempty)
    (hs : ∀ x ∈ A+B, c+c-x ∈ A+B) :
    ∃ u v : E, c = u+v ∧ (∀ x ∈ A, u+u-x ∈ A) ∧ (∀ x ∈ B, v+v-x ∈ B) ∧
      Submodule.span ℝ (shift u A) ≤ Submodule.span ℝ P ∧
      Submodule.span ℝ (shift v B) ≤ Submodule.span ℝ Q := by
  obtain ⟨p,hp⟩ := na
  obtain ⟨q,hq⟩ := nb
  obtain ⟨p',hp',q',hq',he⟩ := mem_add.mp (hs (p+q) (mem_add.mpr ⟨p,hp,q,hq,rfl⟩))
  let u := (1/2:ℝ) • (p+p')
  let v := (1/2:ℝ) • (q+q')
  have hu : u+u = p+p' := by unfold u; rw [← add_smul]; norm_num
  have hv : v+v = q+q' := by unfold v; rw [← add_smul]; norm_num
  have hsum : u+u+(v+v) = c+c := by rw [hu,hv]; calc
    _ = p+q+(p'+q') := by abel
    _ = _ := by rw [he]; abel
  have hec : c = u+v := by
    have hi : (1/2:ℝ) • (u+u+(v+v)) = (1/2:ℝ) • (c+c) := congrArg _ hsum
    norm_num [smul_add,← add_smul] at hi
    exact hi.symm
  let M := Submodule.span ℝ P
  let N := Submodule.span ℝ Q
  have um : u ∈ M := M.smul_mem _ (M.add_mem
    (Submodule.subset_span (ha hp)) (Submodule.subset_span (ha hp')))
  have vn : v ∈ N := N.smul_mem _ (N.add_mem
    (Submodule.subset_span (hb hq)) (Submodule.subset_span (hb hq')))
  have both (a) (ha' : a ∈ A) (b) (hb' : b ∈ B) : u+u-a ∈ A ∧ v+v-b ∈ B := by
    obtain ⟨x,hx,y,hy,hxy⟩ := mem_add.mp (hs (a+b) (mem_add.mpr ⟨a,ha',b,hb',rfl⟩))
    have he' : u+u-a-x = y-(v+v-b) := by
      rw [← sub_eq_zero]
      calc
        _ = (u+u+(v+v))-(a+b)-(x+y) := by abel
        _ = 0 := by rw [hsum,hxy,sub_self]
    have he0 : u+u-a-x = 0 := by
      apply Submodule.disjoint_def.mp hd
      · exact M.sub_mem (M.sub_mem (M.add_mem um um) (Submodule.subset_span (ha ha')))
          (Submodule.subset_span (ha hx))
      rw [he']
      exact N.sub_mem (Submodule.subset_span (hb hy))
        (N.sub_mem (N.add_mem vn vn) (Submodule.subset_span (hb hb')))
    rw [sub_eq_zero.mp he0,← sub_eq_zero.mp (he'.symm.trans he0)]
    exact ⟨hx,hy⟩
  refine ⟨u,v,hec,fun a h => (both a h q hq).1,fun b h => (both p hp b h).2,
    Submodule.span_le.mpr ?_,Submodule.span_le.mpr ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact M.sub_mem (Submodule.subset_span (ha hx)) um
  rintro _ ⟨y,hy,rfl⟩
  exact N.sub_mem (Submodule.subset_span (hb hy)) vn

omit [NormedSpace ℝ E] in
private theorem shift_sum {u v : E} (h : c = u+v) :
    shift c (P + Q) = shift u P + shift v Q := by
  subst c
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_add.mp hx
    exact mem_add.mpr ⟨p-u,⟨p,hp,rfl⟩,q-v,⟨q,hq,rfl⟩,
      by change p-u+(q-v)=p+q-(u+v); abel⟩
  intro hz
  obtain ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩ := mem_add.mp hz
  exact ⟨p+q,mem_add.mpr ⟨p,hp,q,hq,rfl⟩,by change p+q-(u+v)=p-u+(q-v); abel⟩

variable [FiniteDimensional ℝ E]

private theorem reflect_swap {A B : Set E}
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q))
    (ha : A ⊆ P) (hb : B ⊆ Q) (nb : B.Nonempty) (cb : Convex ℝ B)
    (l : E →L[ℝ] ℝ) (hl : ∀ x ∈ B, l x = 1)
    (hs : ∀ x ∈ convexHull ℝ (A ∪ B), c+c-x ∈ convexHull ℝ (A ∪ B)) :
    ∀ x ∈ A, c+c-x ∈ B := by
  obtain ⟨v,hv,hv'⟩ := glue hd 0 l.toLinearMap
  let m := v.toContinuousLinearMap
  have h0 (x) (hx : x ∈ A) : m x = 0 := hv x (ha hx)
  have h1 (x) (hx : x ∈ B) : m x = 1 := (hv' x (hb hx)).trans (hl x hx)
  have hh : normFace (A ∪ B) B m := by
    constructor
    · rintro x (hx|hx)
      · simp [h0 x hx]
      exact (h1 x hx).le
    ext x
    constructor
    · exact fun hx => ⟨Or.inr hx,h1 x hx⟩
    rintro ⟨hx,he⟩
    exact hx.resolve_left (fun hx' => zero_ne_one ((h0 x hx').symm.trans he))
  have hlo : convexHull ℝ (A ∪ B) ⊆ {x | 0 ≤ m x} := by
    apply convexHull_min _ (convex_halfSpace_ge v.isLinear _)
    rintro x (hx|hx)
    · exact (h0 x hx).ge
    exact zero_le_one.trans (h1 x hx).ge
  obtain ⟨b,hb'⟩ := nb
  have hbc : 0 ≤ m (c+c-b) := hlo (hs _ (subset_convexHull ℝ _ (Or.inr hb')))
  rw [map_sub,h1 _ hb'] at hbc
  intro x hx
  have hx' := hs _ (subset_convexHull ℝ _ (Or.inl hx))
  have hn := hh.hull
  rw [cb.convexHull_eq] at hn
  have he : m (c+c-x) = 1 := by
    apply le_antisymm (hn.1 _ hx')
    rw [map_sub,h0 _ hx]
    linarith
  exact hn.2.symm ▸ (show c+c-x ∈ {z ∈ convexHull ℝ (A ∪ B) | m z = 1} from ⟨hx',he⟩)

omit [FiniteDimensional ℝ E] in
private theorem swap_subsingleton {A B : Set E}
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q))
    (ha : A ⊆ P) (hb : B ⊆ Q) (hs : ∀ x ∈ A, c+c-x ∈ B) :
    A.Subsingleton := by
  intro x hx y hy
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp hd
  · exact Submodule.sub_mem _ (Submodule.subset_span (ha hx)) (Submodule.subset_span (ha hy))
  rw [show x-y = (c+c-y)-(c+c-x) by abel]
  exact Submodule.sub_mem _ (Submodule.subset_span (hb (hs y hy)))
    (Submodule.subset_span (hb (hs x hx)))

private theorem free_shift {A B : Set E}
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q))
    (ha : A ⊆ P) (hb : B ⊆ Q) (na : A.Nonempty) (nb : B.Nonempty)
    (ca : Convex ℝ A) (cb : Convex ℝ B)
    (l : E →L[ℝ] ℝ) (hla : ∀ x ∈ A, l x = 1) (hlb : ∀ x ∈ B, l x = 1)
    (hs : ∀ x ∈ convexHull ℝ (A ∪ B), c+c-x ∈ convexHull ℝ (A ∪ B)) :
    Hanner (shift c (convexHull ℝ (A ∪ B))) := by
  have ab := reflect_swap hd ha hb nb cb l hlb hs
  rw [union_comm] at hs
  have ba := reflect_swap hd.symm hb ha na ca l hla hs
  obtain ⟨a,ha'⟩ := na
  have ea := (swap_subsingleton hd ha hb ab).eq_singleton_of_mem ha'
  have eb := (swap_subsingleton hd.symm hb ha ba).eq_singleton_of_mem (ab a ha')
  rw [ea,eb,singleton_union]
  exact shift_pair rfl

private theorem shift_whole (hp : Hanner P)
    (hs : ∀ x ∈ P, c+c-x ∈ P) : Hanner (shift c P) := by
  have h0 : c = 0 := by
    by_contra hn
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ hn
    obtain ⟨x,hx,hm⟩ := hp.central.compact.exists_isMaxOn
      ⟨0,hp.central.zero⟩ l.continuous_of_finiteDimensional.continuousOn
    have hi : l (c+c-(-x)) ≤ l x := hm (hs (-x) (hp.central.symm x hx))
    rw [map_sub,map_add,map_neg,hl] at hi
    linarith
  simpa [shift,h0] using hp

private theorem shifted_segment {p : E}
    (hf : IsExposed ℝ (convexHull ℝ ({p,-p} : Set E)) F) (hn : F.Nonempty)
    (hs : ∀ x ∈ F, c+c-x ∈ F) : Hanner (shift c F) := by
  let K := convexHull ℝ ({p,-p} : Set E)
  by_cases hh : K ⊆ F
  · have he := Subset.antisymm hf.subset hh
    rw [he] at hs ⊢
    exact shift_whole (Hanner.segment p) hs
  obtain ⟨x,hx⟩ := id hn
  obtain ⟨l,hl,_⟩ := normalize (Hanner.segment p).central.symm hf (not_subset.mp hh) hx
  let A := {y ∈ ({p,-p} : Set E) | l y = 1}
  have ha : normFace ({p,-p} : Set E) A l :=
    ⟨fun y hy => hl.1 _ (subset_convexHull ℝ _ hy),rfl⟩
  have he : F = convexHull ℝ A := hl.2.trans ha.hull.2.symm
  have hsub : A.Subsingleton := by
    rintro y ⟨hy,hy'⟩ z ⟨hz,hz'⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      first | rfl | simp only [map_neg] at hy' hz'; linarith
  obtain ⟨z,hz⟩ := convexHull_nonempty_iff.mp (he ▸ hn : (convexHull ℝ A).Nonempty)
  rw [he,hsub.eq_singleton_of_mem hz,convexHull_singleton] at hs ⊢
  exact shift_point (hs z rfl)

/-- Every centrally symmetric nonempty exposed face is Hanner after
translation to its own center. -/
theorem centered_face (hp : Hanner P) :
    ∀ {F : Set E} {c : E}, IsExposed ℝ P F → F.Nonempty →
      (∀ x ∈ F, c+c-x ∈ F) → Hanner (shift c F) := by
  induction hp with
  | point =>
    intro F c hf hn hs
    obtain ⟨x,hx⟩ := hn
    have he : x = 0 := hf.subset hx
    have eq : F = {0} := Subset.antisymm hf.subset (singleton_subset_iff.mpr (he ▸ hx))
    rw [eq] at hs ⊢
    exact shift_whole Hanner.point hs
  | segment p =>
    intro F c hf hn hs
    exact shifted_segment hf hn hs
  | product _ _ hd ia ib =>
    intro F c hf hn hs
    obtain ⟨A,B,ha,hb,na,nb,rfl⟩ := exposed_add hf hn
    obtain ⟨u,v,he,hu,hv,hle,hre⟩ := sum_split hd ha.subset hb.subset na nb hs
    rw [shift_sum he]
    exact Hanner.product (ia ha na hu) (ib hb nb hv) (hd.mono hle hre)
  | @free P Q hp hq hd ip iq =>
    intro F c hf hn hs
    by_cases hh : convexHull ℝ (P ∪ Q) ⊆ F
    · rw [Subset.antisymm hf.subset hh] at hs ⊢
      exact shift_whole (hp.free hq hd) hs
    obtain ⟨x,hx⟩ := id hn
    obtain ⟨l,hl,_⟩ := normalize (hp.free hq hd).central.symm hf (not_subset.mp hh) hx
    let A := {y ∈ P | l y = 1}
    let B := {y ∈ Q | l y = 1}
    have ha : normFace P A l :=
      ⟨fun y hy => hl.1 _ (subset_convexHull ℝ _ (.inl hy)),rfl⟩
    have hb : normFace Q B l :=
      ⟨fun y hy => hl.1 _ (subset_convexHull ℝ _ (.inr hy)),rfl⟩
    have hab : normFace (P ∪ Q) (A ∪ B) l := by
      refine ⟨fun y hy => hl.1 _ (subset_convexHull ℝ _ hy),?_⟩
      ext y
      simp only [A,B,mem_union,mem_ofPred,or_and_right]
    have he : F = convexHull ℝ (A ∪ B) := hl.2.trans hab.hull.2.symm
    have ca := ha.exposed.convex (HannerFace.of_hanner hp).convex
    have cb := hb.exposed.convex (HannerFace.of_hanner hq).convex
    rw [he] at hs hn ⊢
    rcases A.eq_empty_or_nonempty with h0 | na
    · rw [h0,empty_union,cb.convexHull_eq] at hs hn ⊢
      exact iq hb.exposed hn hs
    rcases B.eq_empty_or_nonempty with h0 | nb
    · rw [h0,union_empty,ca.convexHull_eq] at hs hn ⊢
      exact ip ha.exposed hn hs
    exact free_shift hd ha.exposed.subset hb.exposed.subset na nb ca cb l
      (fun _ hy => hy.2) (fun _ hy => hy.2) hs

#print axioms linear_image_on
#print axioms centered_face
end Hanner

theorem HannerFace.centered (h : HannerFace K) (hs : ∀ x ∈ K, -x ∈ K) :
    Hanner K := by
  have hz : (0:E) ∈ K := by
    obtain ⟨x,hx⟩ := h.nonempty
    simpa [smul_neg] using h.convex hx (hs x hx) (a := 1/2) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨U,_,_,_,P,F,f,g,hp,hf,hn,he,hi⟩ := h
  have hg (y) (hy : y ∈ K) : g y ∈ F ∧ f (g y) = y := by
    rw [← he] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [hi x hx]
    exact ⟨hx,rfl⟩
  have sy (x) (hx : x ∈ F) : g 0 + g 0 - x ∈ F := by
    have h' := (hg _ (hs _ (he ▸ mem_image_of_mem f hx))).1
    have hu : g (-f x) = g 0 + g 0 - x := by
      have h₁ : g (-f x) = g.linear (-f x) + g 0 := by simpa using g.map_vadd 0 (-f x)
      have h₂ : g (f x) = g.linear (f x) + g 0 := by simpa using g.map_vadd 0 (f x)
      rw [h₁,map_neg]
      have h₃ := eq_sub_of_add_eq (h₂.symm.trans (hi _ hx))
      rw [h₃]
      abel
    rwa [hu] at h'
  have ha := hp.centered_face hf hn sy
  have hlin (x : U) : f.linear (x-g 0) = f x := by
    change f.linear (x -ᵥ g 0) = f x
    rw [f.linearMap_vsub]
    change f x - f (g 0) = _
    rw [(hg _ hz).2,sub_zero]
  have hspan : Submodule.span ℝ (Hanner.shift (g 0) F) ≤
      LinearMap.ker (g.linear.comp f.linear - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change g.linear (f.linear (x-g 0)) - (x-g 0) = 0
    rw [hlin]
    have h' : g.linear (f x-0) = g (f x)-g 0 := g.linearMap_vsub (f x) 0
    rw [sub_zero,hi _ hx] at h'
    rw [h',sub_self]
  have hi' : InjOn f.linear (Submodule.span ℝ (Hanner.shift (g 0) F) : Set U) := by
    have hv (x) (hx : x ∈ Submodule.span ℝ (Hanner.shift (g 0) F)) :
        g.linear (f.linear x) = x :=
      sub_eq_zero.mp (show g.linear (f.linear x) - x = 0 from hspan hx)
    exact fun x hx y hy hexy => (hv x hx).symm.trans ((congrArg g.linear hexy).trans (hv y hy))
  have h' := ha.linear_image_on f.linear hi'
  rw [Hanner.shift,image_image] at h'
  simpa only [hlin,he] using h'

theorem HannerFace.shift (h : HannerFace K) (c : E) : HannerFace (Hanner.shift c K) := by
  let f := AffineMap.id ℝ E - AffineMap.const ℝ E c
  let g := AffineMap.id ℝ E + AffineMap.const ℝ E c
  exact h.affine_image f g (fun x _ => sub_add_cancel x c)

theorem HannerFace.centered_at (h : HannerFace K)
    (hs : ∀ x ∈ K, c+c-x ∈ K) : Hanner (Hanner.shift c K) := by
  apply (h.shift c).centered
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,hs x hx,by change c+c-x-c = -(x-c); abel⟩

theorem HannerFace.hasCenter (h : HannerFace K) (hs : HasCenter K) :
    ∃ c : E, Hanner (Hanner.shift c K) := by
  obtain ⟨v,hv⟩ := hs
  refine ⟨(1/2:ℝ) • v,h.centered_at ?_⟩
  rw [← add_smul]
  norm_num
  exact hv

#print axioms HannerFace.centered
#print axioms HannerFace.centered_at
#print axioms HannerFace.hasCenter
end Winter
