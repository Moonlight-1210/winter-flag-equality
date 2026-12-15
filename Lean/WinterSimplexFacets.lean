import WinterSimplexStar

/-! The local simplex hypothesis forces all facets to be simplices.
They are precisely the complements of transversals of the equal blocks. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F G : Finset L} {x y z : L}

theorem rankV_le_card (A : Cloud L) (F : Finset L) : A.rankV F ≤ F.card := by
  have h := Submodule.finrank_le (A.Space F)
  rw [Module.finrank_pi,Fintype.card_coe] at h
  exact h

namespace StarData
variable (D : StarData A S F)

def owner (i : L) := if i ∈ F then D.p i else i
def block (x : L) : Finset L := S.filter fun i => D.owner i = x

theorem owner_top (hz : z ∈ S) : D.owner z ∈ S \ F := by
  unfold owner
  split
  · exact D.top z (by assumption)
  exact Finset.mem_sdiff.mpr ⟨hz,by assumption⟩

theorem block_eq (hx : x ∈ S \ F) : D.block x = insert x (D.group x) := by
  obtain ⟨hx,hf⟩ := Finset.mem_sdiff.mp hx
  ext i
  unfold block group
  rw [Finset.mem_filter,Finset.mem_insert,Finset.mem_filter]
  by_cases hi : i ∈ F
  · have ne : i ≠ x := fun e => hf (e ▸ hi)
    simp [owner,hi,D.star.facet.1.1 hi,ne]
  by_cases e : i=x
  · subst i
    simp [owner,hx,hf]
  simp [owner,hi,e]

theorem block_sum (hx : x ∈ S \ F) (u : Func L) :
    ∑ i ∈ D.block x, u i = u x + ∑ i ∈ D.group x, u i := by
  rw [D.block_eq hx,Finset.sum_insert
    (fun h => (Finset.mem_sdiff.mp hx).2 (D.group_sub _ h))]

private theorem sum_omitted {B G : Finset L} {u : Func L}
    (he : ∀ i ∈ B, u i = if i ∈ G then 0 else 1) :
    ∑ i ∈ B, u i = ((B \ G).card : ℝ) := by
  calc
    _ = ∑ i ∈ B, if i ∉ G then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [he i hi]
      by_cases h : i ∈ G <;> simp [h]
    _ = _ := by rw [Finset.sum_boole,Finset.filter_notMem_eq_sdiff]

theorem omitted_total (h : ∀ x ∈ S \ F, (D.block x \ G).card = 1) :
    (S \ G).card = (S \ F).card := by
  have hm : Set.MapsTo D.owner (↑(S \ G) : Set L) (↑(S \ F) : Set L) :=
    fun _ hi => D.owner_top (Finset.mem_sdiff.mp hi).1
  have e (x) : (S \ G).filter (fun i => D.owner i = x) = D.block x \ G := by
    ext i
    simp [block,and_assoc,and_left_comm,and_comm]
  have hh (x) (hx : x ∈ S \ F) := (congrArg Finset.card (e x)).trans (h x hx)
  rw [Finset.card_eq_sum_card_fiberwise hm,Finset.sum_congr rfl hh]
  simp

theorem facet_structure (hg : A.MaxFace G S) :
    G.card = A.rankV G ∧ ∀ x ∈ S \ F, (D.block x \ G).card = 1 := by
  obtain ⟨u,hu,h0,h1⟩ := D.two hg
  have val (i) (hi : i ∈ S) : u i = if i ∈ G then 0 else 1 := by
    split
    · exact h0 _ (by assumption)
    exact h1 _ hi (by assumption)
  have eq (x) (hx : x ∈ S \ F) : ∑ i ∈ D.block x, u i = ((D.block x \ G).card : ℝ) :=
    sum_omitted (fun i hi => val i (Finset.mem_filter.mp hi).1)
  have hsame (x) (hx : x ∈ S \ F) (y) (hy : y ∈ S \ F) :
      (D.block x \ G).card = (D.block y \ G).card := by
    have e := D.common_sum hx hy hu
    rw [← D.block_sum hx,← D.block_sum hy,eq _ hx,eq _ hy] at e
    exact_mod_cast e
  have hs : F.card = A.rankV G := by
    have := rank_facet D.star.facet
    have := rank_facet hg
    have := D.star.size
    omega
  have hr := A.rankV_le_card G
  have ha := Finset.card_sdiff_add_card_eq_card hg.1.1
  have hb := Finset.card_sdiff_add_card_eq_card D.star.facet.1.1
  have hm : 0 < (S \ F).card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr
    D.star.facet.2.1.2)
  have hn : 0 < (S \ G).card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hg.2.1.2)
  have hh (x) (hx : x ∈ S \ F) : (D.block x \ G).card = 1 := by
    have hsum := Finset.sum_fiberwise_of_maps_to (s := S) (t := S \ F) (g := D.owner)
      (fun _ hi => D.owner_top hi) u
    change ∑ y ∈ S \ F, ∑ i ∈ D.block y, u i = _ at hsum
    rw [Finset.sum_congr rfl (fun y hy => (eq y hy).trans
      (congrArg Nat.cast (hsame y hy x hx))),Finset.sum_const,nsmul_eq_mul,
      sum_omitted val] at hsum
    have he : (S \ F).card * (D.block x \ G).card = (S \ G).card := by exact_mod_cast hsum
    have hl : (D.block x \ G).card ≤ 1 := by
      apply Nat.le_of_mul_le_mul_left _ hm
      rw [he,Nat.mul_one]
      omega
    have hp : 0 < (D.block x \ G).card := Nat.pos_of_mul_pos_left (he.symm ▸ hn)
    omega
  have := D.omitted_total hh
  exact ⟨by omega,hh⟩

/-- The equal block sums are the full system of affine relations. -/
theorem interpolate {u : Func L} (he : ∀ x ∈ S \ F, ∀ y ∈ S \ F,
    ∑ i ∈ D.block x, u i = ∑ i ∈ D.block y, u i) :
    ∃ v ∈ A.V, ∀ i ∈ S, v i = u i := by
  let w := ∑ i ∈ F, u i • D.r i
  have hw : w ∈ A.V := A.V.sum_mem (fun i hi => A.V.smul_mem _ (D.bary i hi).1)
  have ew (j) (hj : j ∈ F) : w j = u j := by
    unfold w
    rw [Finset.sum_apply]
    exact (Finset.sum_eq_single_of_mem j hj
      (fun i hi hn => by simp [(D.bary i hi).2.2 j hj,hn])).trans
        (by simp [(D.bary j hj).2.2 j hj])
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr D.star.facet.2.1.2
  obtain ⟨g,hg,h0,h1⟩ := D.two D.star.facet
  let v := w + (u x-w x) • g
  have hv : v ∈ A.V := A.V.add_mem hw (A.V.smul_mem _ hg)
  have e (j) (hj : j ∈ F) : v j = u j := by simp [v,h0 j hj,ew j hj]
  have ex : v x = u x := by
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
    simp [v,h1 x ha hb]
  have es (z) : ∑ i ∈ D.group z, v i = ∑ i ∈ D.group z, u i :=
    Finset.sum_congr rfl (fun i hi => e _ (D.group_sub _ hi))
  refine ⟨v,hv,?_⟩
  intro y hy
  by_cases h : y ∈ F
  · exact e y h
  have hy' := Finset.mem_sdiff.mpr ⟨hy,h⟩
  have ha := he x hx y hy'
  rw [D.block_sum hx,D.block_sum hy'] at ha
  have hb := D.common_sum hx hy' hv
  rw [ex,es,es] at hb
  linarith

theorem facet_iff : A.MaxFace G S ↔ G ⊆ S ∧ ∀ x ∈ S \ F, (D.block x \ G).card = 1 := by
  refine ⟨fun hg => ⟨hg.1.1,(D.facet_structure hg).2⟩,?_⟩
  rintro ⟨hg,he⟩
  have hh := D.omitted_total he
  have hs : G.card = F.card := by
    have := Finset.card_sdiff_add_card_eq_card hg
    have := Finset.card_sdiff_add_card_eq_card D.star.facet.1.1
    omega
  have hss : G ⊂ S := ⟨hg,fun h => by
    have := Finset.card_le_card h
    have := Finset.card_lt_card D.star.facet.2.1
    omega⟩
  have hn : G.Nonempty := Finset.card_pos.mp (hs.symm ▸ Finset.card_pos.mpr D.star.facet.1.2.1)
  let u : Func L := fun i => if i ∈ G then 0 else 1
  have e (x) (hx : x ∈ S \ F) : ∑ i ∈ D.block x, u i = 1 := by
    rw [sum_omitted (G := G) (fun _ _ => rfl),he _ hx,Nat.cast_one]
  obtain ⟨v,hv,ev⟩ := D.interpolate (u := u) (fun x hx y hy => (e x hx).trans (e y hy).symm)
  have hex : A.Ex G S := ⟨hg,hn,v,hv,
    fun i hi => by rw [ev _ (hg hi)]; simp [u,hi],
    fun i hi he' => by rw [ev _ hi]; simp [u,he']⟩
  obtain ⟨J,hj,hgj⟩ := A.over hex hss
  have hj' := (D.facet_structure hj).1
  have := rank_facet hj
  have := rank_facet D.star.facet
  have := D.star.size
  rwa [Finset.eq_of_subset_of_card_le hgj (by omega)]

#print axioms facet_structure
#print axioms interpolate
#print axioms facet_iff
end StarData
end Winter.Cloud
