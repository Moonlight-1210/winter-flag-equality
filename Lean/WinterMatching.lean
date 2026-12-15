import WinterRidgeChain

/-! The opposite-layer classes induce a compatible partition of
the vertices of the base facet. No Hanner hypothesis is used. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F R T C : Finset L} {x y : L} {r s : Func L}

structure Wall (A : Cloud L) (S F R : Finset L) (r : Func L) : Prop where
  facet : A.MaxFace R F
  coord : A.Coord S r
  zero : ∀ z ∈ R, r z = 0
  one : ∀ z ∈ F, z ∉ R → r z = 1
  hits : ∃ z ∈ S \ F, r z = 0

theorem Wall.row (w : A.Wall S F R r) : A.Row F r :=
  ⟨w.coord.1,R,w.facet,w.zero,w.one⟩

theorem TwoLevel.wall (ht : A.TwoLevel S) (hf : A.MaxFace F S) (hr : A.MaxFace R F) :
    ∃ r, A.Wall S F R r := by
  obtain ⟨G,hg,he⟩ := hf.1.lift_facet hr
  obtain ⟨r,hv,h0,h1⟩ := ht hg
  refine ⟨r,hr,⟨hv,fun z hz => if h : z ∈ G then Or.inl (h0 z h)
    else Or.inr (h1 z hz h)⟩,fun z hz => h0 z ((he z (hr.1.1 hz)).mpr hz),
    fun z hz hn => h1 _ (hf.1.1 hz) (mt (he z hz).mp hn),?_⟩
  have hn : ¬ G ⊆ F := by
    intro hs
    have hh := hg.2.2 _ hf.1 hs hf.2.1
    exact hr.2.1.2 (fun i hi => (he i hi).mp (hh hi))
  obtain ⟨z,hz,hzf⟩ := Finset.not_subset.mp hn
  exact ⟨z,Finset.mem_sdiff.mpr ⟨hg.1.1 hz,hzf⟩,h0 z hz⟩

theorem Wall.unique (w : A.Wall S F R r) (w' : A.Wall S F R s)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S) (hx : x ∈ S \ F) : r x = s x := by
  have e (i) (hi : i ∈ F) : r i = s i :=
    if h : i ∈ R then (w.zero _ h).trans (w'.zero _ h).symm
    else (w.one _ hi h).trans (w'.one _ hi h).symm
  obtain ⟨a,ha,har⟩ := w.hits
  obtain ⟨b,hb,hbs⟩ := w'.hits
  obtain ⟨ha,haf⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hb,hbf⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  linarith [ht.equal_diff hf hx hxf ha haf w.coord.1 w'.coord.1 e,
    ht.equal_diff hf hx hxf hb hbf w.coord.1 w'.coord.1 e,
    (w'.coord.effect _ ha).1,(w.coord.effect _ hb).1]

def Colored (S F C : Finset L) (r : Func L) : Prop :=
  ∃ z ∈ S \ F, z ∈ C ∧ r z = 0

def Bottom (A : Cloud L) (S F C : Finset L) :=
  F.filter fun x => ∃ R r, A.Wall S F R r ∧ x ∉ R ∧ Colored S F C r

theorem RespectsRidges.color (h : A.RespectsRidges S F C)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (wr : A.Wall S F R r) (ws : A.Wall S F T s)
    (hx : x ∈ F) (hr : x ∉ R) (hs : x ∉ T) (hc : Colored S F C r) :
    Colored S F C s := by
  let P := fun U => ∃ v, A.Wall S F U v ∧ Colored S F C v
  have step (U V) (_ : A.MaxFace U F) (hV : A.MaxFace V F)
      (hj : A.MaxFace (U ∩ V) U) (hxu : x ∉ U) (hxv : x ∉ V) (hp : P U) : P V := by
    obtain ⟨u,wu,a,ha,hac,hau⟩ := hp
    obtain ⟨v,wv⟩ := ht.wall hf hV
    obtain ⟨j,hj'⟩ := Finset.sdiff_nonempty.mpr hj.2.1.2
    obtain ⟨hjU,hjne⟩ := Finset.mem_sdiff.mp hj'
    have hv : v j = 1 := wv.one _ (wu.facet.1.1 hjU)
      (fun hh => hjne (Finset.mem_inter.mpr ⟨hjU,hh⟩))
    obtain ⟨z,hz,hzu,hzv⟩ := ht.ridge_overlap hf wu.coord wv.coord wu.facet hj wu.zero
      (fun i hi => wv.zero i (Finset.mem_inter.mp hi).2) ⟨j,hjU,hv⟩
      ⟨x,hx,wu.one x hx hxu,wv.one x hx hxv⟩ wu.hits wv.hits
    exact ⟨v,wv,z,hz,h _ wu.coord wu.row a ha z hz hau hzu hac,hzv⟩
  obtain ⟨w,hw,z,hz,hzc,hzw⟩ := (ht.face hf.1).ridge_constant P hx step wr.facet ws.facet
    hr hs ⟨r,wr,hc⟩
  exact ⟨z,hz,hzc,(ws.unique hw ht hf hz).trans hzw⟩

theorem RespectsRidges.support (h : A.RespectsRidges S F C)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (w : A.Wall S F R r) (hx : x ∈ F) (hr : x ∉ R) :
    x ∈ A.Bottom S F C ↔ Colored S F C r := by
  constructor
  · intro hh
    obtain ⟨U,u,hu,hxu,hc⟩ := (Finset.mem_filter.mp hh).2
    exact h.color ht hf hu w hx hxu hr hc
  exact fun hc => Finset.mem_filter.mpr ⟨hx,R,r,w,hr,hc⟩

#print axioms TwoLevel.wall
#print axioms RespectsRidges.color
#print axioms RespectsRidges.support
end Winter.Cloud
