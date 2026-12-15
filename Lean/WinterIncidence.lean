import WinterForbidden

/-! The obstruction after checking two-levelness uses only containment
and membership of vertices. A and B below are facets of the whole body. -/
noncomputable section
open scoped Classical
namespace Winter.Cloud
variable {L : Type*} {C : Cloud L}

/-- F is a facet of a nonempty face Q. Two global facets cover its vertices.
One vertex of Q outside F lies in neither global facet, another in both. -/
def IncidenceObstruction (C : Cloud L) : Prop :=
  ∃ (Q F A B : Finset L),
    C.Ex Q C.P ∧ C.MaxFace F Q ∧ C.MaxFace A C.P ∧ C.MaxFace B C.P ∧
    F ⊆ A ∪ B ∧ ¬ Q ⊆ F ∪ (A ∪ B) ∧ ¬ Q ∩ (A ∩ B) ⊆ F

theorem Forbidden.incidence (hb : C.Forbidden) : C.IncidenceObstruction := by
  obtain ⟨Q,F,x,y,r,s,hq,h,hx,hxf,hy,hyf,
    ⟨⟨_,A,ha,ha0,ha1⟩,hrx,hry⟩,⟨⟨_,B,hb,hb0,hb1⟩,hsx,hsy⟩,hl⟩ := hb
  have hya : y ∈ A := by
    by_contra hn
    exact zero_ne_one (hry.symm.trans (ha1 y (hq.1 hy) hn))
  have hyb : y ∈ B := by
    by_contra hn
    exact zero_ne_one (hsy.symm.trans (hb1 y (hq.1 hy) hn))
  refine ⟨Q,F,A,B,hq,h,ha,hb,?_,?_,fun he =>
    hyf (he (Finset.mem_inter.mpr ⟨hy,Finset.mem_inter.mpr ⟨hya,hyb⟩⟩))⟩
  · intro z hz
    rw [Finset.mem_union]
    by_contra! hn
    have hzp := hq.1 (h.1.1 hz)
    linarith [ha1 z hzp hn.1,hb1 z hzp hn.2,hl z hz]
  intro he
  rcases Finset.mem_union.mp (he hx) with hf|hg
  · exact hxf hf
  rcases Finset.mem_union.mp hg with h'|h'
  · exact zero_ne_one ((ha0 x h').symm.trans hrx)
  exact zero_ne_one ((hb0 x h').symm.trans hsx)

theorem IncidenceObstruction.forbidden (hb : C.IncidenceObstruction)
    (ht : C.TwoLevel C.P) : C.Forbidden := by
  obtain ⟨Q,F,A,B,hq,h,ha,hb,hsub,hn,hm⟩ := hb
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hn
  obtain ⟨y,hy⟩ := Finset.sdiff_nonempty.mpr hm
  obtain ⟨hx,hxf,hxa,hxb⟩ := (by simpa using hx :
    x ∈ Q ∧ x ∉ F ∧ x ∉ A ∧ x ∉ B)
  obtain ⟨⟨hy,hya,hyb⟩,hyf⟩ := (by simpa using hy :
    (y ∈ Q ∧ y ∈ A ∧ y ∈ B) ∧ y ∉ F)
  obtain ⟨r,hr,hr0,hr1⟩ := ht ha
  obtain ⟨s,hs,hs0,hs1⟩ := ht hb
  have hra : C.Row C.P r := ⟨hr,A,ha,hr0,hr1⟩
  have hsb : C.Row C.P s := ⟨hs,B,hb,hs0,hs1⟩
  refine ⟨Q,F,x,y,r,s,hq,h,hx,hxf,hy,hyf,⟨hra,hr1 x (hq.1 hx) hxa,hr0 _ hya⟩,
    ⟨hsb,hs1 x (hq.1 hx) hxb,hs0 _ hyb⟩,?_⟩
  intro z hz
  have hzp := hq.1 (h.1.1 hz)
  rcases Finset.mem_union.mp (hsub hz) with h'|h'
  · rw [hr0 z h',zero_add]
    exact (hsb.effect z hzp).2
  rw [hs0 z h',add_zero]
  exact (hra.effect z hzp).2

theorem cover_iff_incidence (C : Cloud L) :
    C.model.Cover ↔ C.TwoLevel C.P ∧ ¬ C.IncidenceObstruction := by
  rw [cover_iff_rows]
  exact ⟨fun h => ⟨h.1,fun b => h.2 (b.forbidden h.1)⟩,
    fun h => ⟨h.1,fun b => h.2 b.incidence⟩⟩

#print axioms cover_iff_incidence
end Winter.Cloud

namespace Winter
open Set
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset E}

theorem hannerFace_iff_incidence (hn : S.Nonempty) :
    HannerFace (convexHull ℝ (S : Set E)) ↔
      (polytope S).TwoLevel (vertices S) ∧ ¬ (polytope S).IncidenceObstruction := by
  rw [← extension_iff_hannerFace ⟨S,rfl⟩ ((Finset.coe_nonempty.mpr hn).convexHull (𝕜 := ℝ)),
      ← cover_iff_extendsEffects]
  exact Cloud.cover_iff_incidence _

end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {S : Finset E}

theorem flag_equality_iff_incidence (hs : affineSpan ℝ (S : Set E) = ⊤) :
    W (convexHull ℝ (S : Set E)) = allFlagCount (convexHull ℝ (S : Set E)) ↔
      (polytope S).TwoLevel (vertices S) ∧ ¬ (polytope S).IncidenceObstruction := by
  rw [all_flag_equality_iff hs,← cover_iff_extendsEffects]
  exact Cloud.cover_iff_incidence _

end
#print axioms hannerFace_iff_incidence
#print axioms flag_equality_iff_incidence
end Winter
