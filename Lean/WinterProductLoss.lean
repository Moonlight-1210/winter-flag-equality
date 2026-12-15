import WinterTopSplice
import WinterForbidden

/-! A minimal forbidden configuration cannot use a product facet. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud

variable {L : Type*} {A : Cloud L} {S F T : Finset L} {b x y : L} {r s : Func L}

def Blocked (A : Cloud L) (S F : Finset L) : Prop :=
  A.MaxFace F S ∧ ∃ x ∈ S \ F, ∃ y ∈ S \ F,
    ∃ r s, A.Rises A.P x y r ∧ A.Rises A.P x y s ∧ ∀ i ∈ F, r i + s i ≤ 1

private theorem varying (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F) (h : A.Rises A.P x y r) : Varies F r := by
  obtain ⟨a,ha⟩ := hf.1.2.1
  by_contra hn
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  have e := ht.equal_diff hf hx hxf hy hyf h.1.1 (A.V.smul_mem (r a) A.unit)
    (fun i hi => by simpa using (show r i = r a from by_contra fun ne => hn ⟨i,hi,a,ha,ne⟩))
  simp [h.2] at e

private theorem one_on (h : A.Coord F r) (hv : Varies F r) : ∃ x ∈ F, r x = 1 := by
  obtain ⟨i,hi,j,hj,ne⟩ := hv
  rcases h.2 i hi with he|he
  · exact ⟨j,hj,(h.2 j hj).resolve_left fun hh => ne (he.trans hh.symm)⟩
  exact ⟨i,hi,he⟩

private theorem same_side (ht : A.TwoLevel F) (p : A.Partners F b T)
    (hr : A.Coord F r) (hs : A.Coord F s) (hv : Varies F s)
    (h : ∀ i ∈ F, r i + s i ≤ 1) (hm : Varies T r) : Varies T s := by
  by_contra hn
  obtain ⟨a,ha,he⟩ := one_on (A := A) (F := T) (r := r) ⟨hr.1,fun j hj => hr.2 _ (p.sub hj)⟩ hm
  obtain ⟨x,hx,hx'⟩ := one_on hs hv
  obtain ⟨c,hc,hm'⟩ := p.matchLabel x hx
  obtain ⟨z,hz,ez⟩ := hm'.splice ht p.sub hx hc ha
  obtain ⟨hz,hza⟩ := Finset.mem_filter.mp hz
  have hsc : s a = s c := by_contra fun e => hn ⟨_,ha,_,hc,e⟩
  linarith [h z hz,hza r hr.1 hr.2 hm,ez _ hs.1]

private theorem next_facet (hf : A.MaxFace F S) {I G : Finset L}
    (hI : A.MaxFace I F) (hg : A.MaxFace G S) (e : ∀ i ∈ F, i ∈ G ↔ i ∈ I) :
    A.MaxFace I G ∧ (G \ F).Nonempty := by
  have hsub : I ⊆ G := fun i hi => (e i (hI.1.1 hi)).mpr hi
  have hq := (hI.1.trans hf.1).restrict hsub hg.1.1
  have ht := rank_facet hf
  have hu := rank_facet hI
  have hv := rank_facet hg
  have hn : ¬ G ⊆ I := by
    intro hn
    have e' := Finset.Subset.antisymm hn hsub
    rw [e'] at hv
    omega
  refine ⟨⟨hq,⟨hsub,hn⟩,?_⟩,Finset.sdiff_nonempty.mpr fun h =>
    hn (fun i hi => (e i (h hi)).mp hi)⟩
  intro J hj hij hjg
  by_contra hne
  have h₁ := hj.rank_strict hjg.2
  have h₂ := (hq.restrict hij hj.1).rank_strict hne
  omega

private theorem lower_pair (ht : A.TwoLevel S) (hr : A.Reached S)
    (hf : A.MaxFace F S) (p : A.Partners F b T) (hproper : ¬ F ⊆ T)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F)
    (hu : A.Rises A.P x y r) (hv : A.Rises A.P x y s)
    (h : ∀ i ∈ F, r i + s i ≤ 1) (hrT : Varies T r) (hsT : Varies T s) :
    ∃ G I, A.MaxFace G S ∧ A.Blocked G I ∧ I ⊆ F := by
  obtain ⟨I,hI,hTI⟩ := A.over (p.exposed (ht.face hf.1) (.step hr hf)) ⟨p.sub,hproper⟩
  obtain ⟨G,hG,he⟩ := hf.1.lift_facet hI
  obtain ⟨hi,z,hz⟩ := next_facet hf hI hG he
  obtain ⟨hzg,hzf⟩ := Finset.mem_sdiff.mp hz
  have hz' := Finset.mem_sdiff.mpr ⟨hG.1.1 hzg,hzf⟩
  obtain ⟨g,hg,h0,h1⟩ := ht hG
  have hc : A.Coord S g := ⟨hg,fun i h' => if e : i ∈ G then Or.inl (h0 _ e)
    else Or.inr (h1 _ h' e)⟩
  have hgT : ∀ i ∈ T, g i = 0 :=
    fun i h' => h0 i ((he i (p.sub h')).mpr (hTI h'))
  have hn : ¬ Varies T g := by
    rintro ⟨i,hi,j,hj,hne⟩
    exact hne ((hgT _ hi).trans (hgT _ hj).symm)
  have go (w) (hw : w ∈ S \ F) : ∃ w' ∈ G \ I, r w' = r w ∧ s w' = s w := by
    obtain ⟨w',hw',hval⟩ := p.top_splice ht hf hw hz'
    obtain ⟨hw',hne⟩ := Finset.mem_sdiff.mp hw'
    have he' := ((hval g hc).2 hn).trans (h0 z hzg)
    have hG' : w' ∈ G := by_contra fun e => zero_ne_one (he'.symm.trans (h1 _ hw' e))
    exact ⟨w',Finset.mem_sdiff.mpr ⟨hG',fun e => hne (hI.1.1 e)⟩,
      (hval r ⟨hu.1.1,fun j hj => hu.1.binary j (A.inside hr hj)⟩).1 hrT,
      (hval s ⟨hv.1.1,fun j hj => hv.1.binary j (A.inside hr hj)⟩).1 hsT⟩
  obtain ⟨a,ha,ra,sa⟩ := go x hx
  obtain ⟨c,hc',rc,sc⟩ := go y hy
  exact ⟨G,I,hG,⟨hi,a,ha,c,hc',r,s,⟨hu.1,ra.trans hu.2.1,rc.trans hu.2.2⟩,
    ⟨hv.1,sa.trans hv.2.1,sc.trans hv.2.2⟩,fun i h' => h i (hI.1.1 h')⟩,hI.1.1⟩

theorem Blocked.descend_product (h : A.Blocked S F) (ht : A.TwoLevel S)
    (hr : A.Reached S) (p : A.Partners F b T) (hproper : ¬ F ⊆ T) (hn : 1 < T.card) :
    ∃ G I, A.MaxFace G S ∧ A.Blocked G I ∧ I ⊆ F := by
  obtain ⟨hf,x,hx,y,hy,r,s,hu,hv,h⟩ := h
  have hsub := Finset.Subset.trans hf.1.1 (A.inside hr)
  have hft := ht.face hf.1
  have hc : A.Coord F r := ⟨hu.1.1,fun i hi => hu.1.binary _ (hsub hi)⟩
  have hd : A.Coord F s := ⟨hv.1.1,fun i hi => hv.1.binary _ (hsub hi)⟩
  have hrF := varying ht hf hx hy hu
  have hsF := varying ht hf hx hy hv
  by_cases hrT : Varies T r
  · exact lower_pair ht hr hf p hproper hx hy hu hv h hrT (same_side hft p hc hd hsF h hrT)
  have hsT : ¬ Varies T s := fun h' =>
    hrT (same_side hft p hd hc hrF (fun i hi => by rw [add_comm]; exact h i hi) h')
  have hdual : ¬ F ⊆ A.fibre F T b := by
    intro hh
    apply hn.not_ge
    apply Finset.card_le_one.mpr
    intro i hi j hj
    apply hft.separate (.step hr hf) (p.sub hi) (p.sub hj)
    intro u hu
    by_contra ne
    exact no_vary_fibre hu ⟨i,hi,j,hj,ne⟩ b
      ⟨i,hh (p.sub hi),j,hh (p.sub hj),ne⟩
  exact lower_pair ht hr hf (p.dual hft) hdual hx hy hu hv h
    ((p.varies_dual hft hc).mpr ⟨hrF,hrT⟩) ((p.varies_dual hft hd).mpr ⟨hsF,hsT⟩)

#print axioms Blocked.descend_product
end Winter.Cloud
