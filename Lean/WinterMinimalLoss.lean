import WinterProductVertices

/-! A forbidden pattern can always be located at a join of Hanner
faces, without assuming a decomposition of the input polytope. -/
noncomputable section
open scoped Classical Pointwise
open AffineExtension Set
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F I : Finset L}

/-- The pair occurs here and nowhere inside a smaller exposed face. -/
structure FirstLoss (A : Cloud L) (S F : Finset L) : Prop where
  face : A.Ex S A.P
  pair : A.Blocked S F
  minimal : ∀ {G T}, A.Ex G A.P → G ⊂ S → ¬ A.Blocked G T

theorem Forbidden.first (h : A.Forbidden) : ∃ S F, A.FirstLoss S F := by
  let bad := A.P.powerset.filter fun Q => A.Ex Q A.P ∧ ∃ H, A.Blocked Q H
  have mem (Q) : Q ∈ bad ↔ A.Ex Q A.P ∧ ∃ H, A.Blocked Q H :=
    ⟨fun hh => (Finset.mem_filter.mp hh).2,fun hh =>
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hh.1.1,hh⟩⟩
  obtain ⟨Q,H,x,y,r,s,hq,hf,hx,hxf,hy,hyf,hr,hs,he⟩ := h
  obtain ⟨S,hS,hl⟩ := bad.exists_min_image Finset.card ⟨Q,(mem Q).mpr ⟨hq,H,hf,x,
    Finset.mem_sdiff.mpr ⟨hx,hxf⟩,y,Finset.mem_sdiff.mpr ⟨hy,hyf⟩,r,s,hr,hs,he⟩⟩
  obtain ⟨hs',F,hF⟩ := (mem S).mp hS
  exact ⟨S,F,hs',hF,fun {G T} hg he' h' =>
    (Finset.card_lt_card he').not_ge (hl G ((mem G).mpr ⟨hg,T,h'⟩))⟩

theorem FirstLoss.no_product (h : A.FirstLoss S F) (ht : A.TwoLevel A.P) {b : L}
    (p : A.Partners F b I) (hne : 1 < I.card) : F ⊆ I := by
  by_contra hh
  obtain ⟨G,T,hg,hb,_⟩ := h.pair.descend_product (ht.face h.face)
    (reached_of_ex .root h.face) p hh hne
  exact h.minimal (hg.1.trans h.face) hg.2.1 hb

theorem Blocked.no_center (h : A.Blocked S F) (ht : A.TwoLevel S) (hq : S ⊆ A.P)
    {τ : L → L} (htau : A.Reflection F τ) : False := by
  obtain ⟨hf,x,hx,y,hy,r,s,hr,hs,he⟩ := h
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  have hh (u) (hu : A.Rises A.P x y u) (j) (hj : j ∈ F) : 1 ≤ u j + u (τ j) := by
    have hw : ∃ i ∈ F, u i = 1 := by
      by_contra! hn
      have h0 (i) (hi : i ∈ F) : u i = 0 :=
        (hu.1.binary _ (hq (hf.1.1 hi))).resolve_right (hn _ hi)
      have hd := ht.equal_diff hf hx hxf hy hyf hu.1.1 A.V.zero_mem h0
      simp [hu.2] at hd
    obtain ⟨i,hi,e⟩ := hw
    rw [htau.sum _ hu.1.1 j hj i hi,e]
    exact le_add_of_nonneg_right (hu.1.effect _ (hq (hf.1.1 (htau.mem i hi)))).1
  have eq (j) (hj : j ∈ F) : (r+s) j = (1 : Func L) j := by
    change r j + s j = 1
    linarith [hh _ hr j hj,hh _ hs j hj,he j hj,he _ (htau.mem j hj)]
  have hd := ht.equal_diff hf hx hxf hy hyf (A.V.add_mem hr.1.1 hs.1.1) A.unit eq
  norm_num [hr.2,hs.2] at hd

#print axioms Forbidden.first
#print axioms FirstLoss.no_product
#print axioms Blocked.no_center
end Winter.Cloud

namespace Winter
open Cloud
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P S F I : Finset E}

theorem Cloud.FirstLoss.proper_hanner (h : (polytope P).FirstLoss S F)
    (ht : (polytope P).TwoLevel (vertices P)) (hi : (polytope P).Ex I S) (hp : I ⊂ S) :
    HannerFace (convexHull ℝ (I : Set E)) := by
  let A := polytope P
  have hi' := hi.trans h.face
  have e : vertices I = I := true_subset (P := P) hi'.1
  rw [hannerFace_iff_rows hi.2.1,e]
  refine ⟨ht.face hi',?_⟩
  rintro ⟨Q,T,x,y,r,s,hq,hf,hx,hxf,hy,hyf,hr,hs,he⟩
  change (polytope I).Ex Q (vertices I) at hq
  rw [e] at hq
  have hq' : A.Ex Q I := hq
  have hQ := hq'.trans hi'
  have hsub : Q ⊂ S := ⟨hq'.1.trans hi.1,fun hh => hp.2 (hh.trans hq'.1)⟩
  apply h.minimal hQ hsub (T := T)
  have hu : r+s ∈ A.V := A.V.add_mem hr.1.1 hs.1.1
  have hb (z) (hz : z ∈ T) : (r+s) z = 0 ∨ (r+s) z = 1 := by
    have hz' : z ∈ (polytope I).P := by
      change z ∈ vertices I
      rw [e]
      exact hq'.1 (hf.1.1 hz)
    simp only [Pi.add_apply]
    rcases hr.1.binary _ hz' with er|er <;> rcases hs.1.binary _ hz' with es|es <;>
      (first | left; linarith [he _ hz] | right; linarith [he _ hz])
  have hgap : 1 < (r+s) x - (r+s) y := by norm_num [hr.2,hs.2]
  obtain ⟨a,ha,_,hb'⟩ := ht.extract hQ hf hx hxf hy hyf (r+s) hu hb (by linarith)
  obtain ⟨b,hb'',hpair⟩ := hb' hgap
  exact ⟨hf,x,Finset.mem_sdiff.mpr ⟨hx,hxf⟩,y,Finset.mem_sdiff.mpr ⟨hy,hyf⟩,a,b,ha,hb'',
    fun i hh => (hpair i hh).trans (he i hh)⟩

theorem Cloud.FirstLoss.join (h : (polytope P).FirstLoss S F)
    (ht : (polytope P).TwoLevel (vertices P)) : JoinShape (convexHull ℝ (F : Set E)) := by
  have hf := h.pair.1
  have hsub : F ⊆ vertices P := hf.1.1.trans h.face.1
  have hh := h.proper_hanner ht hf.1 hf.2.1
  rcases hh.structure_theorem with ⟨c,hc⟩|hp|hj
  · have hs := reflection_of_central (c := (1/2:ℝ) • c) hsub (by
      intro x hx
      rw [← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]
      exact hc x hx)
    exact (h.pair.no_center (ht.face h.face) h.face.1 hs).elim
  · obtain ⟨_,_,p,hn,hm⟩ := hp.partners hsub
    exact (hn (h.no_product ht p hm)).elim
  exact hj

#print axioms Cloud.FirstLoss.proper_hanner
#print axioms Cloud.FirstLoss.join
end Winter
