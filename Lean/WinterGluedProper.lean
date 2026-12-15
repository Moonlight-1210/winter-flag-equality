import WinterGluedAssembly
import WinterHannerJoin
import WinterClassification

/-! Every proper face meeting both blocks is a join. Consequently the
Hanner face property of all proper faces passes in both directions. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud.Glued
variable {L : Type*} {A : Cloud L} {S B D F : Finset L}
  {c : StrongDual ℝ (A.Space S)}

theorem right_eq (h : A.Glued S B D c) (hs : F ⊆ S) : F \ (B ∩ F) = D ∩ F := by
  ext i
  rw [Finset.mem_sdiff,Finset.mem_inter,Finset.mem_inter]
  constructor
  · rintro ⟨hi,hn⟩
    exact ⟨(h.cases (hs hi)).resolve_left (fun he => hn ⟨he,hi⟩),hi⟩
  rintro ⟨hi,hj⟩
  exact ⟨hj,fun e => Finset.disjoint_left.mp h.disjoint e.1 hi⟩

theorem detaches (h : A.Glued S B D c) (he : A.Ex F S) (hp : F ⊂ S)
    (hb : (B ∩ F).Nonempty) (hd : (D ∩ F).Nonempty) : A.Detaches (B ∩ F) F := by
  rw [← h.right_eq he.1] at hd
  refine ⟨hb,⟨Finset.inter_subset_right,Finset.sdiff_nonempty.mp hd⟩,?_⟩
  intro u hu
  obtain ⟨G,hG,hsub⟩ := A.over he hp
  let b := c (A.rep S u hu) / c (A.axis S G)
  have hv := A.V.smul_mem b (A.sl hG).1
  have eq : c (A.rep S u hu) = c (A.rep S _ hv) := by
    change c (A.rep S u hu) = c (b • direction hG)
    rw [← axis_eq hG,map_smul,smul_eq_mul,div_mul_cancel₀ _ (h.axis_pos hG).ne']
  obtain ⟨w,hw,h1,h2⟩ := h.glue _ hu _ hv eq
  refine ⟨w,hw,?_⟩
  intro i hi
  split
  · rename_i hj
    exact h1 _ (Finset.mem_inter.mp hj).1
  rename_i hn
  have hj := (h.cases (he.1 hi)).resolve_left (fun e => hn (Finset.mem_inter.mpr ⟨e,hi⟩))
  simp [h2 i hj,(A.sl hG).2.1 _ (hsub hi)]

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P X Y Z T : Finset E} {d : StrongDual ℝ ((polytope P).Space X)}

theorem proper_hanner (h : (polytope P).Glued X Y Z d)
    (hy : ∀ G, (polytope P).Ex G Y → G ⊂ Y → HannerFace (convexHull ℝ (G : Set E)))
    (hz : ∀ G, (polytope P).Ex G Z → G ⊂ Z → HannerFace (convexHull ℝ (G : Set E)))
    (he : (polytope P).Ex T X) (hp : T ⊂ X) : HannerFace (convexHull ℝ (T : Set E)) := by
  by_cases hb : (Y ∩ T).Nonempty
  · have hb' := hy _ (h.trace_ex he hb) (h.trace_strict he hp)
    by_cases hd : (Z ∩ T).Nonempty
    · apply (h.detaches he hp hb hd).hannerFace hb'
      rw [h.right_eq he.1]
      exact hz _ (h.symm.trace_ex he hd) (h.symm.trace_strict he hp)
    have e : Y ∩ T = T := Finset.Subset.antisymm Finset.inter_subset_right fun i hi =>
      Finset.mem_inter.mpr ⟨(h.cases (he.1 hi)).resolve_right
        (fun hj => hd ⟨i,Finset.mem_inter.mpr ⟨hj,hi⟩⟩),hi⟩
    rwa [e] at hb'
  have e : Z ∩ T = T := Finset.Subset.antisymm Finset.inter_subset_right fun i hi =>
    Finset.mem_inter.mpr ⟨(h.cases (he.1 hi)).resolve_left
      (fun hj => hb ⟨i,Finset.mem_inter.mpr ⟨hj,hi⟩⟩),hi⟩
  have hd : (Z ∩ T).Nonempty := by rw [e]; exact he.2.1
  have hd' := hz _ (h.symm.trace_ex he hd) (h.symm.trace_strict he hp)
  rwa [e] at hd'

theorem proper_hanner_iff (h : (polytope P).Glued X Y Z d) :
    (∀ G, (polytope P).Ex G X → G ⊂ X → HannerFace (convexHull ℝ (G : Set E))) ↔
    (∀ G, (polytope P).Ex G Y → G ⊂ Y → HannerFace (convexHull ℝ (G : Set E))) ∧
    (∀ G, (polytope P).Ex G Z → G ⊂ Z → HannerFace (convexHull ℝ (G : Set E))) := by
  refine ⟨fun hx => ⟨?_,?_⟩,fun ⟨hy,hz⟩ _ => h.proper_hanner hy hz⟩
  · exact fun _ he hp => hx _ (h.proper_left he hp)
      ⟨he.1.trans h.sub_left,fun e => hp.2 (h.sub_left.trans e)⟩
  exact fun _ he hp => hx _ (h.symm.proper_left he hp)
    ⟨he.1.trans h.sub_right,fun e => hp.2 (h.sub_right.trans e)⟩

theorem of_hanner_summands [FiniteDimensional ℝ E] (h : (polytope P).Glued X Y Z d)
    (hy : HannerFace (convexHull ℝ (Y : Set E))) (hz : HannerFace (convexHull ℝ (Z : Set E)))
    (he : (polytope P).Ex T X) (hp : T ⊂ X) : HannerFace (convexHull ℝ (T : Set E)) := by
  apply h.proper_hanner _ _ he hp
  · intro G hg _
    exact (extension_iff_hannerFace ⟨G,rfl⟩ (Finset.coe_nonempty.mpr hg.2.1).convexHull).mp
      (hy.extendsEffects.on_face ⟨Y,rfl⟩ (exposed_of_cloud_ex hg))
  intro G hg _
  exact (extension_iff_hannerFace ⟨G,rfl⟩ (Finset.coe_nonempty.mpr hg.2.1).convexHull).mp
    (hz.extendsEffects.on_face ⟨Z,rfl⟩ (exposed_of_cloud_ex hg))

end Geometry
#print axioms detaches
#print axioms proper_hanner_iff
#print axioms of_hanner_summands
end Winter.Cloud.Glued
