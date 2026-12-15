import WinterSimplexFacets

/-! Facets are parametrized by one choice from each equal block.
The resulting flag formula uses the actual maximal-face recursion. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F G : Finset L} {x y z : L}

private theorem simplex_erase (h : F.card = A.rankV F) (hn : 1 < F.card)
    (i : L) (hi : i ∈ F) : A.MaxFace (F.erase i) F := by
  have htop : A.Space F = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,Fintype.card_coe]
    exact h.symm
  let d (z : F) : ℝ := if i = z.val then 1 else 0
  have hd : d ∈ A.Space F := by rw [htop]; exact Submodule.mem_top
  obtain ⟨u,hu⟩ := hd
  have e (j) (hj : j ∈ F) : u.val j = if i = j then 1 else 0 :=
    congrFun hu ⟨j,hj⟩
  have cut : A.Ex (F.erase i) F := by
    refine ⟨Finset.erase_subset _ _,Finset.card_pos.mp (by
      have := Finset.card_erase_add_one hi
      omega),u.val,u.property,?_,?_⟩
    · intro j hj
      obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
      rw [e j hj',if_neg hne.symm]
    intro j hj hn
    have eq : i = j := by_contra fun ne => hn (Finset.mem_erase.mpr ⟨Ne.symm ne,hj⟩)
    rw [e _ hj,if_pos eq]
    exact zero_lt_one
  refine ⟨cut,Finset.erase_ssubset hi,?_⟩
  intro G hg hl hs j hj
  refine Finset.mem_erase.mpr ⟨?_,hg.1 hj⟩
  intro he
  apply hs.2
  intro k hk
  by_cases he' : k = i
  · rwa [he',← he]
  exact hl (Finset.mem_erase.mpr ⟨he',hk⟩)

private theorem simplex_child (h : F.card = A.rankV F) (hg : A.MaxFace G F) :
    G.card = A.rankV G := by
  have := A.rankV_le_card G
  have := rank_facet hg
  have := Finset.card_lt_card hg.2.1
  omega

theorem simplex_facet_count (h : F.card = A.rankV F) (hn : 1 < F.card) :
    (A.facets F).card = F.card := by
  let f : F → A.facets F := fun i => ⟨F.erase i,mem_facets.mpr (simplex_erase h hn _ i.property)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j e
      have ee : F.erase i = F.erase j := congrArg Subtype.val e
      apply Subtype.ext
      by_contra he
      have hj := Finset.mem_erase.mpr ⟨Ne.symm he,j.property⟩
      rw [ee] at hj
      exact Finset.notMem_erase _ _ hj
    rintro ⟨G,hG⟩
    have hg := mem_facets.mp hG
    obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr hg.2.1.2
    obtain ⟨hi,hng⟩ := Finset.mem_sdiff.mp hi
    have hsub : G ⊆ F.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨fun e => hng (e ▸ hj),hg.1.1 hj⟩
    exact ⟨⟨i,hi⟩,Subtype.ext (Finset.Subset.antisymm
      (hg.2.2 _ (simplex_erase h hn _ hi).1 hsub (Finset.erase_ssubset hi)) hsub)⟩
  simpa using (Fintype.card_of_bijective hf).symm

theorem simplex_flags {F : Finset L} (h : F.card = A.rankV F) :
    A.flags F = F.card.factorial := by
  by_cases hs : F.card ≤ 1
  · rw [flags,if_pos hs]
    rcases (show F.card = 0 ∨ F.card = 1 by omega) with e|e <;> rw [e] <;> rfl
  have hh := lt_of_not_ge hs
  have e (G) (hG : G ∈ A.facets F) : A.flags G = (F.card-1).factorial := by
    have hg := mem_facets.mp hG
    have hc := simplex_child h hg
    rw [simplex_flags hc,h,rank_facet hg,Nat.add_sub_cancel,hc]
  rw [flags,if_neg hs,Finset.sum_attach _ A.flags,Finset.sum_congr rfl e,
    Finset.sum_const,smul_eq_mul,simplex_facet_count h hh]
  have hp : 1 ≤ F.card := by omega
  simpa [Nat.sub_add_cancel hp] using (Nat.factorial_succ (F.card-1)).symm
termination_by F.card
decreasing_by exact Finset.card_lt_card hg.2.1

namespace StarData
variable (D : StarData A S F)

abbrev Picks := (x : ↑(S \ F)) → D.block x

def omitPicked (f : D.Picks) : Finset L :=
  S \ Finset.univ.image (fun x => (f x).val)

theorem omitted (f : D.Picks) (x : ↑(S \ F)) :
    D.block x \ D.omitPicked f = {(f x).val} := by
  ext i
  rw [Finset.mem_sdiff,Finset.mem_singleton]
  constructor
  · rintro ⟨hi,hno⟩
    obtain ⟨his,hix⟩ := Finset.mem_filter.mp hi
    have hm : i ∈ Finset.univ.image (fun z => (f z).val) :=
      by_contra fun hn => hno (Finset.mem_sdiff.mpr ⟨his,hn⟩)
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hm
    have e : z = x := Subtype.ext ((Finset.mem_filter.mp (f z).property).2.symm.trans hix)
    rw [e]
  rintro rfl
  exact ⟨(f x).property,fun h => (Finset.mem_sdiff.mp h).2
    (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)⟩

def choiceFacet (f : D.Picks) : A.facets S :=
  ⟨D.omitPicked f,mem_facets.mpr (D.facet_iff.mpr ⟨Finset.sdiff_subset,
    fun x hx => by rw [D.omitted f ⟨x,hx⟩]; simp⟩)⟩

theorem choice_bijective : Function.Bijective D.choiceFacet := by
  constructor
  · intro f g e
    have eq : D.omitPicked f = D.omitPicked g := congrArg Subtype.val e
    funext x
    apply Subtype.ext
    have h := D.omitted f x
    rw [eq,D.omitted g x] at h
    exact (Finset.singleton_inj.mp h).symm
  rintro ⟨G,hG⟩
  obtain ⟨hg,he⟩ := D.facet_iff.mp (mem_facets.mp hG)
  have hh (x : ↑(S \ F)) : ∃ j : D.block x, D.block x \ G = {j.val} := by
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (he _ x.property)
    have hm : j ∈ D.block x \ G := by simp [hj]
    exact ⟨⟨j,(Finset.mem_sdiff.mp hm).1⟩,hj⟩
  choose f hf using hh
  refine ⟨f,Subtype.ext ?_⟩
  change D.omitPicked f = G
  ext i
  by_cases hs : i ∈ S
  · let x : ↑(S \ F) := ⟨D.owner i,D.owner_top hs⟩
    have hb : i ∈ D.block x := Finset.mem_filter.mpr ⟨hs,rfl⟩
    have e := (D.omitted f x).trans (hf x).symm
    have hiff := Finset.ext_iff.mp e i
    simpa only [Finset.mem_sdiff,hb,true_and,not_iff_not] using hiff
  have hn : i ∉ G := fun h => hs (hg h)
  simp [omitPicked,hs,hn]

theorem facet_count (hx : x ∈ S \ F) :
    (A.facets S).card = ((D.group x).card + 1) ^ (S \ F).card := by
  have h (y : ↑(S \ F)) : Fintype.card (D.block y) = (D.group x).card + 1 := by
    rw [Fintype.card_coe,D.block_eq y.property,
      Finset.card_insert_of_notMem
        (fun hm => (Finset.mem_sdiff.mp y.property).2 (D.group_sub _ hm)),
      D.equal_size y.property hx]
  rw [← Fintype.card_coe,← Fintype.card_of_bijective D.choice_bijective,
    Fintype.card_pi,Finset.prod_congr rfl (fun y _ => h y),Finset.prod_const,
    Finset.card_univ,Fintype.card_coe]

theorem flags_formula (hx : x ∈ S \ F) :
    A.flags S = ((D.group x).card+1) ^ (S \ F).card * F.card.factorial := by
  have hh : 1 < S.card :=
    lt_of_le_of_lt (Finset.card_pos.mpr D.star.facet.1.2.1) (Finset.card_lt_card D.star.facet.2.1)
  have e (G) (hg : G ∈ A.facets S) : A.flags G = F.card.factorial := by
    have hf := mem_facets.mp hg
    have hc := (D.facet_structure hf).1
    have := D.star.size
    have := rank_facet hf
    have := rank_facet D.star.facet
    exact (simplex_flags hc).trans (congrArg Nat.factorial (by omega))
  rw [flags,if_neg hh.not_ge,Finset.sum_attach _ A.flags,Finset.sum_congr rfl e,
    Finset.sum_const,smul_eq_mul,D.facet_count hx]

end StarData
#print axioms simplex_flags
#print axioms StarData.facet_count
#print axioms StarData.flags_formula
end Winter.Cloud
