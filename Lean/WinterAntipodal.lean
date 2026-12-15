import WinterHannerJoin

/-! The classical antipodality of disjoint faces of Hanner bodies,
by induction on sums and products, then transport to Hanner faces. -/
noncomputable section
open scoped Classical Pointwise
open Set WinterPolar
namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K P Q F G U V : Set E}

def FaceAntipodal (K : Set E) : Prop :=
  ∀ ⦃F G : Set E⦄, IsExposed ℝ K F → IsExposed ℝ K G → F.Nonempty → G.Nonempty →
    Disjoint F G → ∃ v : E →ₗ[ℝ] ℝ, (∀ x ∈ K, |v x| ≤ 1) ∧
      (∀ x ∈ F, v x = 1) ∧ ∀ x ∈ G, v x = -1

namespace FaceAntipodal

private theorem eq_hull {a : ℝ} (v : E →ₗ[ℝ] ℝ) (he : ∀ x ∈ K, v x = a) :
    ∀ x ∈ convexHull ℝ K, v x = a := by
  have h1 : convexHull ℝ K ⊆ {x | v x ≤ a} :=
    convexHull_min (fun x hx => (he x hx).le) (convex_halfSpace_le v.isLinear _)
  have h2 : convexHull ℝ K ⊆ {x | a ≤ v x} :=
    convexHull_min (fun x hx => (he x hx).ge) (convex_halfSpace_ge v.isLinear _)
  exact fun _ hx => le_antisymm (h1 hx) (h2 hx)

private theorem norm_hull {l : E →L[ℝ] ℝ} (h : normFace (convexHull ℝ K) F l) :
    convexHull ℝ (K ∩ F) = F := by
  have hl : normFace K (K ∩ F) l := by
    refine ⟨fun _ hx => h.1 _ (subset_convexHull ℝ _ hx),?_⟩
    rw [h.2]
    ext x
    exact ⟨fun hx => ⟨hx.1,hx.2.2⟩,fun hx => ⟨hx.1,subset_convexHull ℝ _ hx.1,hx.2⟩⟩
  exact hl.hull.2.trans h.2.symm

private theorem support (hp : Hanner.Central P) {l : E →L[ℝ] ℝ} (h : normFace P F l) :
    (∀ x ∈ P, |l x| ≤ 1) ∧ ∀ x ∈ F, l x = 1 := by
  refine ⟨?_,fun x hx => by rw [h.2] at hx; exact hx.2⟩
  intro x hx
  have hh := h.1 _ (hp.symm _ hx)
  rw [map_neg] at hh
  exact abs_le.mpr ⟨neg_le.mp hh,h.1 _ hx⟩

private theorem component (ha : FaceAntipodal P) (hp : Hanner.Central P)
    (hs : P ⊆ K) {l m : E →L[ℝ] ℝ} (hf : normFace K F l)
    (hg : normFace K G m) (hd : Disjoint F G) :
    ∃ v : E →ₗ[ℝ] ℝ, (∀ x ∈ P, |v x| ≤ 1) ∧ (∀ x ∈ P ∩ F, v x = 1) ∧
      ∀ x ∈ P ∩ G, v x = -1 := by
  have h1 : normFace P (P ∩ F) l := by
    refine ⟨fun _ hx => hf.1 _ (hs hx),?_⟩
    rw [hf.2]
    ext x
    exact ⟨fun hx => ⟨hx.1,hx.2.2⟩,fun hx => ⟨hx.1,hs hx.1,hx.2⟩⟩
  have h2 : normFace P (P ∩ G) m := by
    refine ⟨fun _ hx => hg.1 _ (hs hx),?_⟩
    rw [hg.2]
    ext x
    exact ⟨fun hx => ⟨hx.1,hx.2.2⟩,fun hx => ⟨hx.1,hs hx.1,hx.2⟩⟩
  by_cases nf : (P ∩ F).Nonempty
  · by_cases ng : (P ∩ G).Nonempty
    · exact ha h1.exposed h2.exposed nf ng (hd.mono inter_subset_right inter_subset_right)
    exact ⟨l.toLinearMap,(support hp h1).1,(support hp h1).2,fun _ hx => (ng ⟨_,hx⟩).elim⟩
  refine ⟨-m.toLinearMap,?_,fun _ hx => (nf ⟨_,hx⟩).elim,?_⟩
  · intro x hx
    change |-(m x)| ≤ 1
    rw [abs_neg]
    exact (support hp h2).1 _ hx
  exact fun x hx => congrArg Neg.neg ((support hp h2).2 _ hx)

theorem free (ha : FaceAntipodal P) (hb : FaceAntipodal Q)
    (hp : Hanner.Central P) (hq : Hanner.Central Q)
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q)) :
    FaceAntipodal (convexHull ℝ (P ∪ Q)) := by
  rintro F G hf hg ⟨x,hx⟩ ⟨y,hy⟩ hh
  have hc := hp.free hq hd
  obtain ⟨l,hl,_⟩ := normalize hc.symm hf ⟨y,hg.subset hy,fun h => disjoint_left.mp hh h hy⟩ hx
  obtain ⟨m,hm,_⟩ := normalize hc.symm hg ⟨x,hf.subset hx,disjoint_left.mp hh hx⟩ hy
  obtain ⟨a,ap,af,ag⟩ := ha.component hp (subset_union_left.trans (subset_convexHull ℝ _)) hl hm hh
  obtain ⟨b,bq,bf,bg⟩ := hb.component hq (subset_union_right.trans (subset_convexHull ℝ _)) hl hm hh
  obtain ⟨v,va,vb⟩ := Hanner.glue hd a b
  have hbd : ∀ z ∈ P ∪ Q, |v z| ≤ 1 := by
    rintro z (hz|hz)
    · rw [va _ hz]; exact ap _ hz
    rw [vb _ hz]; exact bq _ hz
  refine ⟨v,?_,?_,?_⟩
  · have h1 : convexHull ℝ (P ∪ Q) ⊆ {x | v x ≤ 1} :=
      convexHull_min (fun i hi => (abs_le.mp (hbd _ hi)).2) (convex_halfSpace_le v.isLinear _)
    have h2 : convexHull ℝ (P ∪ Q) ⊆ {x | -1 ≤ v x} :=
      convexHull_min (fun i hi => (abs_le.mp (hbd _ hi)).1) (convex_halfSpace_ge v.isLinear _)
    exact fun _ hz => abs_le.mpr ⟨h2 hz,h1 hz⟩
  · rw [← norm_hull hl]
    apply eq_hull
    rintro z ⟨hz|hz,he⟩
    · exact (va _ hz).trans (af _ ⟨hz,he⟩)
    exact (vb _ hz).trans (bf _ ⟨hz,he⟩)
  rw [← norm_hull hm]
  apply eq_hull
  rintro z ⟨hz|hz,he⟩
  · exact (va _ hz).trans (ag _ ⟨hz,he⟩)
  exact (vb _ hz).trans (bg _ ⟨hz,he⟩)

private theorem product_left (ha : FaceAntipodal P)
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q))
    (hf : IsExposed ℝ P F) (hg : IsExposed ℝ P G) (hu : U ⊆ Q) (hv : V ⊆ Q)
    (nf : F.Nonempty) (ng : G.Nonempty) (hh : Disjoint F G) :
    ∃ v : E →ₗ[ℝ] ℝ, (∀ x ∈ P + Q, |v x| ≤ 1) ∧ (∀ x ∈ F + U, v x = 1) ∧
      ∀ x ∈ G + V, v x = -1 := by
  obtain ⟨a,ap,af,ag⟩ := ha hf hg nf ng hh
  obtain ⟨v,va,vb⟩ := Hanner.glue hd a 0
  have eq (x) (hx : x ∈ P) (y) (hy : y ∈ Q) : v (x+y) = a x := by
    rw [map_add,va _ hx,vb _ hy,LinearMap.zero_apply,add_zero]
  refine ⟨v,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    rw [eq _ hx _ hy]
    exact ap _ hx
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    exact (eq _ (hf.subset hx) _ (hu hy)).trans (af _ hx)
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  exact (eq _ (hg.subset hx) _ (hv hy)).trans (ag _ hx)

theorem product (ha : FaceAntipodal P) (hb : FaceAntipodal Q)
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q)) :
    FaceAntipodal (P + Q) := by
  intro F G hf hg nf ng hh
  obtain ⟨A,B,ha',hb',na,nb,rfl⟩ := Hanner.exposed_add hf nf
  obtain ⟨C,D,hc,hd',nc,nd,rfl⟩ := Hanner.exposed_add hg ng
  by_cases h : Disjoint A C
  · exact ha.product_left hd ha' hc hb'.subset hd'.subset na nc h
  obtain ⟨x,hx,hx'⟩ := Set.not_disjoint_iff.mp h
  have h' : Disjoint B D := Set.disjoint_left.mpr (fun y hy hy' => disjoint_left.mp hh
    (mem_add.mpr ⟨x,hx,y,hy,rfl⟩) (mem_add.mpr ⟨x,hx',y,hy',rfl⟩))
  rw [add_comm P Q,add_comm A B,add_comm C D]
  exact hb.product_left hd.symm hb' hd' ha'.subset hc.subset nb nd h'

theorem segment (p : E) : FaceAntipodal (convexHull ℝ ({p,-p} : Set E)) := by
  rintro F G hf hg ⟨x,hx⟩ ⟨y,hy⟩ hh
  have hc := Hanner.segment_central p
  obtain ⟨l,hl,_⟩ := normalize hc.symm hf ⟨y,hg.subset hy,fun h => disjoint_left.mp hh h hy⟩ hx
  obtain ⟨m,hm,_⟩ := normalize hc.symm hg ⟨x,hf.subset hx,disjoint_left.mp hh hx⟩ hy
  have hs := support hc hl
  refine ⟨l.toLinearMap,hs.1,hs.2,?_⟩
  obtain ⟨a,ha,haf⟩ := convexHull_nonempty_iff.mp (show
    (convexHull ℝ (({p,-p} : Set E) ∩ F)).Nonempty by rw [norm_hull hl]; exact ⟨x,hx⟩)
  rw [← norm_hull hm]
  apply eq_hull
  rintro b ⟨hb,hbg⟩
  have ne : a ≠ b := fun e => disjoint_left.mp hh (e ▸ haf) hbg
  have e : b = -a := by
    simp only [mem_insert_iff,mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all
  rw [e,map_neg]
  exact congrArg Neg.neg (hs.2 _ haf)

end FaceAntipodal

theorem Hanner.antipodal [FiniteDimensional ℝ E] (h : Hanner K) : FaceAntipodal K := by
  induction h with
  | point =>
    rintro F G hf hg ⟨x,hx⟩ ⟨y,hy⟩ hd
    have ex : x = 0 := hf.subset hx
    have ey : y = 0 := hg.subset hy
    exact (disjoint_left.mp hd hx ((ey.trans ex.symm) ▸ hy)).elim
  | segment x => exact .segment x
  | product _ _ hd hp hq => exact hp.product hq hd
  | free h k hd hp hq => exact hp.free hq h.central k.central hd

#print axioms Hanner.antipodal
end Winter
