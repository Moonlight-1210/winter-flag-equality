import WinterSunTwoLevel
import WinterIntrinsicBound

/-! A strict gap between scalar and simultaneous extension bounds on
one simplex facet of a twelve-dimensional two-level polytope. -/
noncomputable section
open scoped Classical
open Module
namespace Winter.Sun

theorem base_card : F.card = 12 := by
  rw [← Fintype.card_coe,← Fintype.card_congr labels]
  norm_num [Row,Node]

theorem base_rank : A.rankV F = 12 := by
  have hs : A.Space F = ⊤ := by
    rw [Cloud.Space,LinearMap.range_eq_top]
    intro u
    let a : Row → ℝ := u ∘ labels
    refine ⟨⟨lin a,lin_mem a⟩,?_⟩
    funext i
    obtain ⟨j,rfl⟩ := labels.surjective i
    exact lin_atom a j
  rw [Cloud.rankV,hs,finrank_top,finrank_pi,Fintype.card_coe,base_card]

theorem dimension : finrank ℝ (vectorSpan ℝ (convexHull ℝ (S : Set E))) = 12 := by
  have he : finrank ℝ E = 12 := by
    rw [finrank_pi]
    norm_num [Row,Node]
  have h := rank_le_direction S (show S.Nonempty from ⟨_,col_mem allLeaves⟩)
  change A.rankV S ≤ _ at h
  rw [Cloud.rank_facet base_face,base_rank] at h
  rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan]
  exact le_antisymm ((Submodule.finrank_le _).trans_eq he) (Nat.le_of_succ_le_succ h)

private theorem col_inj : Function.Injective col := by
  intro u v he
  have e (n : Node) : bit u n = bit v n := congrFun he (n,true)
  rcases u with f|⟨i,a⟩ <;> rcases v with g|⟨j,b⟩
  · congr 1
    funext k
    have h := e (k,true)
    cases hf : f k <;> cases hg : g k <;> simp [bit,hf,hg] at h ⊢
  · have h := e (j,false)
    simp [bit] at h
  · have h := e (i,false)
    simp [bit] at h
  · have h : i=j := by simpa [bit] using (e (i,false)).symm
    subst j
    have e' := e (i,true)
    cases a <;> cases b <;> simp [bit] at e' ⊢

theorem vertex_count : (vertices S).card = 26 := by
  rw [vertices_eq,S,Finset.card_union_of_disjoint,base_card,
    Finset.card_image_of_injective _ col_inj,Finset.card_univ]
  · norm_num [Word]
  rw [Finset.disjoint_left]
  intro x hx h
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp h
  exact (Finset.mem_sdiff.mp (col_off w)).2 hx

private theorem radius_eq (w : Word) (c : F → ℝ) :
    (∑ i : F, |bary i (col w) - c i|) = rad w (c ∘ labels) := by
  rw [← labels.sum_comp (fun i : F => |bary i (col w) - c i|)]
  apply Finset.sum_congr rfl
  intro i _
  change |bary (atom i) (col w) - c (labels i)| = _
  rw [bary_atom]
  rfl

private theorem column_dist_eq (w v : Word) :
    (Cloud.columnDist F bary (col w) (col v) : ℝ) = dist w v := by
  let c : F → ℝ := fun i => bary i (col v)
  have hh : c ∘ labels = col v := by
    ext i
    change bary (atom i) (col v) = _
    rw [bary_atom]
    rfl
  have h := radius_eq w c
  rw [hh] at h
  refine Eq.trans ?_ h
  let f (i : E) : ℝ := if bary i (col w) ≠ bary i (col v) then 1 else 0
  have hf : ∑ i ∈ F, f i = (Cloud.columnDist F bary (col w) (col v) : ℝ) := by
    unfold f
    rw [← Finset.sum_filter]
    simp [Cloud.columnDist]
  rw [← hf,← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro i _
  have hb := (barycentric i i.property).2.1
  rcases hb _ (col_mem w) with e|e <;> rcases hb _ (col_mem v) with g|g <;>
    norm_num [f,c,e,g]

theorem individual (a : ℝ) : A.LiftBound S F a ↔ 4 ≤ a := by
  rw [Cloud.liftBound_iff_columns twoLevel base_face barycentric]
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨_,h⟩
    have e := h _ (Finset.mem_sdiff.mp (col_off allLeaves))
      _ (Finset.mem_sdiff.mp (col_off singleCore))
    rw [column_dist_eq,dist_eq] at e
    linarith
  intro ha
  refine ⟨by linarith,fun x hx y hy => ?_⟩
  obtain ⟨w,rfl⟩ := top_cases (Finset.mem_sdiff.mpr hx)
  obtain ⟨v,rfl⟩ := top_cases (Finset.mem_sdiff.mpr hy)
  rw [column_dist_eq]
  linarith [dist_le w v]

theorem simultaneous (a : ℝ) : A.LinearLiftBound S F a ↔ 9/2 ≤ a := by
  rw [Cloud.linearLiftBound_iff_radius twoLevel base_face barycentric]
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨_,c,h⟩
    exact rad_lower (c ∘ labels) a (fun w => (radius_eq w c).symm.trans_le
      (h _ (Finset.mem_sdiff.mp (col_off w))))
  intro ha
  refine ⟨by linarith,center ∘ labels.symm,fun x hx => ?_⟩
  obtain ⟨w,rfl⟩ := top_cases (Finset.mem_sdiff.mpr hx)
  rw [radius_eq,show (center ∘ labels.symm) ∘ labels = center by funext i; simp]
  exact (rad_le w).trans ha

theorem separation :
    A.TwoLevel (vertices S) ∧ A.MaxFace F (vertices S) ∧
      finrank ℝ (vectorSpan ℝ (convexHull ℝ (S : Set E))) = 12 ∧
      (vertices S).card = 26 ∧ F.card = 12 ∧ A.rankV F = 12 ∧
      (∀ a, A.LiftBound (vertices S) F a ↔ 4 ≤ a) ∧
      (∀ a, A.LinearLiftBound (vertices S) F a ↔ 9/2 ≤ a) := by
  rw [vertices_eq]
  exact ⟨twoLevel,base_face,dimension,by simpa [vertices_eq] using vertex_count,
    base_card,base_rank,individual,simultaneous⟩

#print axioms separation
end Winter.Sun
