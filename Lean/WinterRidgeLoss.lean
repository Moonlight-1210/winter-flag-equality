import WinterJoinLoss
import WinterHamming

/-! A blocked pair in a minimal upper face cannot be contained in
the second facet at any ridge of the lower face. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F T G : Finset L} {x y i : L}

theorem FirstLoss.ridge (h : A.FirstLoss S F) (ht : A.TwoLevel A.P)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F)
    {u : Func L} (hu : u ∈ A.V) (hb : ∀ z ∈ F, u z = 0 ∨ u z = 1)
    (hd : 1 < u x - u y) (hT : A.MaxFace T F) (hG : A.MaxFace G S)
    (he : ∀ j ∈ F, j ∈ G ↔ j ∈ T) (ha : x ∈ G) (hc : y ∈ G) : False := by
  have hf := h.pair.1
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨r,hr,_,hs⟩ := ht.extract h.face hf hx hxf hy hyf u hu hb (by linarith)
  obtain ⟨s,hs,hle⟩ := hs hd
  have hsub : T ⊆ G := fun j hj => (he j (hT.1.1 hj)).mpr hj
  have hq := (hT.1.trans hf.1).restrict hsub hG.1.1
  have hi : A.MaxFace T G := by
    refine ⟨hq,⟨hsub,fun hh => hxf (hT.1.1 (hh ha))⟩,?_⟩
    intro J hj hij hjg
    by_contra hne
    have h₁ := hj.rank_strict hjg.2
    have h₂ := (hq.restrict hij hj.1).rank_strict hne
    have := rank_facet hf
    have := rank_facet hT
    have := rank_facet hG
    omega
  apply h.minimal (hG.1.trans h.face) hG.2.1 (T := T)
  refine ⟨hi,x,Finset.mem_sdiff.mpr ⟨ha,fun hz => hxf (hT.1.1 hz)⟩,
    y,Finset.mem_sdiff.mpr ⟨hc,fun hz => hyf (hT.1.1 hz)⟩,r,s,hr,hs,?_⟩
  intro z hz
  exact (hle z (hT.1.1 hz)).trans ((hb z (hT.1.1 hz)).elim
    (fun e => e.le.trans zero_le_one) (fun e => e.le))

/-- Every affine function zero on a ridge, positive on the rest
of F and nonnegative on S, cannot vanish at both witnesses. -/
theorem FirstLoss.ridge_slack (h : A.FirstLoss S F) (ht : A.TwoLevel A.P)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F)
    {u : Func L} (hu : u ∈ A.V) (hb : ∀ z ∈ F, u z = 0 ∨ u z = 1)
    (hd : 1 < u x - u y) (hT : A.MaxFace T F)
    {r : Func L} (hr : r ∈ A.V) (hp : ∀ z ∈ S, 0 ≤ r z) (ht0 : ∀ z ∈ T, r z = 0)
    (hi : i ∈ F) (hne : r i ≠ 0) (ha : r x = 0) (hc : r y = 0) : False := by
  have hf := h.pair.1
  have hz := A.zeros hr hp (Finset.mem_sdiff.mp hx).1 ha
  obtain ⟨G,hg,hsub,hni⟩ := hz.over_avoiding (hf.1.1 hi)
    (fun he => hne (Finset.mem_filter.mp he).2)
  have htG : T ⊆ G := fun j hj => hsub
    (Finset.mem_filter.mpr ⟨hf.1.1 (hT.1.1 hj),ht0 j hj⟩)
  have he : ∀ j ∈ F, j ∈ G ↔ j ∈ T := by
    have he : A.Ex (F ∩ G) F := by
      obtain ⟨a,ha⟩ := hT.1.2.1
      obtain ⟨g,hg',h0,h1⟩ := hg.1.2.2
      exact ⟨Finset.inter_subset_left,⟨a,Finset.mem_inter.mpr ⟨hT.1.1 ha,htG ha⟩⟩,
        g,hg',fun j hj => h0 _ (Finset.mem_inter.mp hj).2,
        fun j hj hn => h1 _ (hf.1.1 hj) (fun hx => hn (Finset.mem_inter.mpr ⟨hj,hx⟩))⟩
    have e := hT.2.2 _ he (fun j hj => Finset.mem_inter.mpr ⟨hT.1.1 hj,htG hj⟩)
      ⟨he.1,fun hh => hni (Finset.mem_inter.mp (hh hi)).2⟩
    exact fun j hj => ⟨fun h' => e (Finset.mem_inter.mpr ⟨hj,h'⟩), fun h' => htG h'⟩
  exact h.ridge ht hx hy hu hb hd hT hg he
    (hsub (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1,ha⟩))
    (hsub (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1,hc⟩))

#print axioms FirstLoss.ridge
#print axioms FirstLoss.ridge_slack
end Winter.Cloud
