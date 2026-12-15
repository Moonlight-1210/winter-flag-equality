import WinterSimultaneous

/-! A local simplex condition around one facet of a two-level polytope. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F : Finset L} {x y : L}

/-- The base facet is a simplex and each facet meeting it in a ridge
is a simplex. No hypothesis is imposed on other facets. -/
structure SimplexStar (A : Cloud L) (S F : Finset L) : Prop where
  facet : A.MaxFace F S
  size : F.card = A.rankV F
  neighbor : ∀ i ∈ F, ∀ G, A.MaxFace G S → G ∩ F = F.erase i → G.card = A.rankV G

structure StarData (A : Cloud L) (S F : Finset L) where
  two : A.TwoLevel S
  star : A.SimplexStar S F
  r : L → Func L
  p : L → L
  bary : A.BinaryBarycentric S F r
  top : ∀ i ∈ F, p i ∈ S \ F
  value : ∀ i ∈ F, ∀ y ∈ S \ F, r i y = if p i = y then 0 else 1

private theorem SimplexStar.row (h : A.SimplexStar S F) (ht : A.TwoLevel S)
    (i : L) (hi : i ∈ F) :
    ∃ r ∈ A.V, (∀ z ∈ S, r z = 0 ∨ r z = 1) ∧
      (∀ j ∈ F, r j = if i = j then 1 else 0) ∧
      ∃ x ∈ S \ F, ∀ y ∈ S \ F, r y = if x = y then 0 else 1 := by
  obtain ⟨a,ha⟩ := ht.barycentric h.facet.1 h.size
  obtain ⟨hu,hb,he⟩ := ha i hi
  obtain ⟨g,hg,h0,h1⟩ := ht h.facet
  obtain ⟨x,hx,hm⟩ := (S \ F).exists_min_image (a i) (Finset.sdiff_nonempty.mpr h.facet.2.1.2)
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  let v := a i - a i x • g
  have hv : v ∈ A.V := A.V.sub_mem hu (A.V.smul_mem _ hg)
  have ev (j) (hj : j ∈ F) : v j = if i=j then 1 else 0 := by simp [v,h0 j hj,he j hj]
  have hp (z) (hz : z ∈ S) : 0 ≤ v z := by
    by_cases e : z ∈ F
    · rw [ev z e]; split <;> norm_num
    simpa [v,h1 z hz e] using hm z (Finset.mem_sdiff.mpr ⟨hz,e⟩)
  have hex := A.zeros hv hp hx (by simp [v,h1 x hx hxf])
  obtain ⟨G,hG,hsub,hni⟩ := hex.over_avoiding (h.facet.1.1 hi)
    (by simp [ev i hi])
  have hgf : G ∩ F = F.erase i := by
    ext j
    rw [Finset.mem_inter,Finset.mem_erase]
    refine ⟨fun ⟨hj,hf⟩ => ⟨fun e => hni (e ▸ hj),hf⟩,?_⟩
    rintro ⟨ne,hf⟩
    exact ⟨hsub (Finset.mem_filter.mpr ⟨h.facet.1.1 hf,by rw [ev j hf,if_neg ne.symm]⟩),hf⟩
  have hcard : (G \ F).card = 1 := by
    have hh := Finset.card_sdiff_add_card_inter G F
    rw [hgf] at hh
    have := h.neighbor i hi G hG hgf
    have := rank_facet hG
    have := rank_facet h.facet
    have := h.size
    have := Finset.card_erase_add_one hi
    omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hcard
  have hz' : z ∈ G \ F := by simp [hz]
  obtain ⟨r,hr,hr0,hr1⟩ := ht hG
  refine ⟨r,hr,fun j hj => if e : j ∈ G then Or.inl (hr0 _ e) else Or.inr (hr1 j hj e),?_,
    z,Finset.mem_sdiff.mpr ⟨hG.1.1 (Finset.mem_sdiff.mp hz').1,(Finset.mem_sdiff.mp hz').2⟩,?_⟩
  · intro j hj
    split
    · rename_i e
      subst j
      exact hr1 i (h.facet.1.1 hi) hni
    rename_i ne
    have hh : j ∈ G ∩ F := by rw [hgf]; exact Finset.mem_erase.mpr ⟨Ne.symm ne,hj⟩
    exact hr0 _ (Finset.mem_inter.mp hh).1
  intro y hy
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  split
  · rename_i e
    subst y
    exact hr0 _ (Finset.mem_sdiff.mp hz').1
  rename_i ne
  exact hr1 _ hy (fun h' => ne ((Finset.mem_singleton.mp
    (show y ∈ ({z} : Finset L) by rw [← hz]; exact Finset.mem_sdiff.mpr ⟨h',hyf⟩)).symm))

theorem SimplexStar.data (h : A.SimplexStar S F) (ht : A.TwoLevel S) :
    Nonempty (StarData A S F) := by
  obtain ⟨j,hj⟩ := h.facet.1.2.1
  let _ : Nonempty L := ⟨j⟩
  choose! r hr hb he p hp hv using h.row ht
  exact ⟨ht,h,r,p,fun i hi => ⟨hr i hi,hb i hi,he i hi⟩,hp,hv⟩

namespace StarData
variable (D : StarData A S F)

def group (x : L) : Finset L := F.filter fun i => D.p i = x

theorem group_sub (x) : D.group x ⊆ F := Finset.filter_subset _ _

theorem common_sum (hx : x ∈ S \ F) (hy : y ∈ S \ F) {u : Func L} (hu : u ∈ A.V) :
    u x + ∑ i ∈ D.group x, u i = u y + ∑ i ∈ D.group y, u i := by
  let v := ∑ i ∈ F, u i • D.r i
  have hv : v ∈ A.V := A.V.sum_mem (fun i hi => A.V.smul_mem _ (D.bary i hi).1)
  have ev (j) (hj : j ∈ F) : v j = u j := by
    unfold v
    rw [Finset.sum_apply]
    exact (Finset.sum_eq_single_of_mem j hj
      (fun i hi hn => by simp [(D.bary i hi).2.2 j hj,hn])).trans
        (by simp [(D.bary j hj).2.2 j hj])
  have e (z) (hz : z ∈ S \ F) : v z + ∑ i ∈ D.group z, u i = ∑ i ∈ F, u i := by
    unfold v group
    rw [Finset.sum_apply,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Pi.smul_apply,smul_eq_mul,D.value i hi z hz]
    split <;> simp
  have ex := e x hx
  have ey := e y hy
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  linarith [D.two.equal_diff D.star.facet hx hxf hy hyf hv hu ev]

theorem equal_size (hx : x ∈ S \ F) (hy : y ∈ S \ F) :
    (D.group x).card = (D.group y).card := by
  simpa using D.common_sum hx hy A.unit

theorem positive (hx : x ∈ S \ F) : 0 < (D.group x).card := by
  obtain ⟨i,hi⟩ := D.star.facet.1.2.1
  rw [D.equal_size hx (D.top _ hi)]
  exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩

theorem partition (hx : x ∈ S \ F) : F.card = (S \ F).card * (D.group x).card := by
  have e : F.card = ∑ y ∈ S \ F, (D.group y).card :=
    Finset.card_eq_sum_card_fiberwise (f := D.p) (fun i hi => D.top i hi)
  rw [e,Finset.sum_congr rfl (fun y hy => D.equal_size hy hx)]
  simp

theorem column_dist (hx : x ∈ S \ F) (hy : y ∈ S \ F) (hne : x ≠ y) :
    columnDist F D.r x y = (D.group x).card + (D.group y).card := by
  have e : F.filter (fun i => D.r i x ≠ D.r i y) = D.group x ∪ D.group y := by
    ext i
    by_cases hi : i ∈ F
    · simp only [group,Finset.mem_filter,Finset.mem_union,hi,D.value i hi _ hx,
        D.value i hi _ hy]
      split <;> split <;> grind
    simp [group,hi]
  rw [columnDist,e,Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  exact fun i hi hj =>
    hne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

theorem linear_bound (hx : x ∈ S \ F) : A.LinearLiftBound S F (D.group x).card := by
  have hl : 1 ≤ (D.group x).card := D.positive hx
  refine (linearLiftBound_iff_radius D.two D.star.facet D.bary _).mpr
    ⟨by exact_mod_cast hl,fun _ => 1,?_⟩
  intro z hz
  rw [Finset.sum_coe_sort F (fun i => |D.r i z-1|),D.equal_size hx hz]
  have e : ∑ i ∈ F, |D.r i z-1| = ∑ i ∈ F, if D.p i = z then (1:ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [D.value i hi z hz]
    split <;> norm_num
  rw [e,← Finset.sum_filter]
  simp [group]

theorem costs (hx : x ∈ S \ F) (hy : y ∈ S \ F) (hne : x ≠ y) (a : ℝ) :
    (A.LiftBound S F a ↔ ((D.group x).card : ℝ) ≤ a) ∧
    (A.LinearLiftBound S F a ↔ ((D.group x).card : ℝ) ≤ a) := by
  have lo (h : A.LiftBound S F a) : ((D.group x).card : ℝ) ≤ a := by
    have e := ((liftBound_iff_columns D.two D.star.facet D.bary _).mp h).2 x hx y hy
    rw [D.column_dist hx hy hne,D.equal_size hy hx,Nat.cast_add] at e
    linarith
  have hi (h : ((D.group x).card : ℝ) ≤ a) : A.LinearLiftBound S F a := by
    obtain ⟨R,hr,he,hb⟩ := D.linear_bound hx
    exact ⟨R,hr,he,fun u hu z hz => (hb u hu z hz).trans h⟩
  exact ⟨⟨lo,fun h => (hi h).scalar⟩,⟨fun h => lo h.scalar,hi⟩⟩

end StarData
#print axioms SimplexStar.data
#print axioms StarData.common_sum
#print axioms StarData.partition
#print axioms StarData.costs
end Winter.Cloud
