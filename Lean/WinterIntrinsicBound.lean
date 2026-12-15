import WinterExtensionBound
import WinterAllFaces
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Intrinsic dimension and bounded extension on every ordinary face.
The generating set may contain redundant points. -/
noncomputable section
open scoped Classical
open Set Module
namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S T : Finset E} {F : Set E}

theorem rank_le_direction (S : Finset E) (hn : T.Nonempty) :
    (polytope S).rankV T ≤ finrank ℝ (vectorSpan ℝ (T : Set E)) + 1 := by
  obtain ⟨p,hp⟩ := hn
  let D := vectorSpan ℝ (T : Set E)
  let d (x : T) : D := ⟨x.val-p,vsub_mem_vectorSpan ℝ (s := (T : Set E)) x.property hp⟩
  let f : ((D →ₗ[ℝ] ℝ) × ℝ) →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun b x => b.1 (d x) + b.2
      map_add' := by intro a b; ext x; simp; ring
      map_smul' := by intro c b; ext x; simp [mul_add] }
  have h : (polytope S).Space T ≤ LinearMap.range f := by
    rintro _ ⟨⟨u,l,c,he⟩,rfl⟩
    refine ⟨(l.comp D.subtype,u p),?_⟩
    funext x
    change l (x.val - p) + u p = u x
    rw [map_sub,he,he]
    ring
  have hh := (Submodule.finrank_mono h).trans f.finrank_range_le
  rw [finrank_prod,Module.finrank_linearMap_self,finrank_self] at hh
  exact hh

omit [FiniteDimensional ℝ E] in
private theorem hull_abs_bound {v : E → ℝ} (hv : v ∈ affineSpace E) {c : ℝ}
    (hb : ∀ x ∈ T, |v x| ≤ c) : ∀ x ∈ convexHull ℝ (T : Set E), |v x| ≤ c := by
  obtain ⟨l,b,he⟩ := hv
  have hlo : convexHull ℝ (T : Set E) ⊆ {x | -c-b ≤ l x} := by
    apply convexHull_min _ (convex_halfSpace_ge l.isLinear _)
    intro x hx
    exact sub_le_iff_le_add.mpr ((abs_le.mp (hb x hx)).1.trans_eq (he x))
  have hup : convexHull ℝ (T : Set E) ⊆ {x | l x ≤ c-b} := by
    apply convexHull_min _ (convex_halfSpace_le l.isLinear _)
    intro x hx
    exact le_sub_iff_add_le.mpr ((he x).symm.trans_le (abs_le.mp (hb x hx)).2)
  intro x hx
  rw [he,abs_le]
  exact ⟨sub_le_iff_le_add.mp (hlo hx),le_sub_iff_add_le.mp (hup hx)⟩

/-- The floor bound with the intrinsic dimension of the body. -/
theorem two_level_intrinsic_bound [Nonempty F]
    (ht : (polytope S).TwoLevel (vertices S))
    (hc : Convex ℝ F) (hf : IsExtreme ℝ (convexHull ℝ (S : Set E)) F)
    (u : (affineSpan ℝ F) →ᵃ[ℝ] ℝ)
    (hb : ∀ x : F, |u ⟨x,mem_affineSpan ℝ x.property⟩| ≤ 1) :
    ∃ v ∈ affineSpace E, (∀ x : F, v x = u ⟨x,mem_affineSpan ℝ x.property⟩) ∧
      ∀ x ∈ convexHull ℝ (S : Set E), |v x| ≤
        max 1 (↑(finrank ℝ (vectorSpan ℝ (convexHull ℝ (S : Set E))) / 2) : ℝ) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty F)
  obtain ⟨w,hw,he⟩ := to_ambient u
  have h := exposed_of_convex_extreme hc hf
  rw [← vertices_hull S] at h ⊢
  have he' := cloud_ex_of_exposed S h ⟨p,p.property⟩
  have hsmall (z) (hz : z ∈ (vertices S).filter (· ∈ F)) : |w z| ≤ 1 := by
    have hzf := (Finset.mem_filter.mp hz).2
    exact (congrArg (fun t : ℝ => |t|) (he ⟨z,mem_affineSpan ℝ hzf⟩)).trans_le (hb ⟨z,hzf⟩)
  obtain ⟨v,hv,heq,hb'⟩ := ht.extension_bound .root he' hw hsmall
  refine ⟨v,hv,?_,?_⟩
  · have hagr := affine_agree_hull hv hw heq
    rw [exposed_hull h] at hagr
    exact fun x => (hagr x x.property).trans (he ⟨x,mem_affineSpan ℝ x.property⟩)
  have hn := he'.2.1.mono he'.1
  have hr := rank_le_direction S hn
  rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan]
  apply hull_abs_bound hv
  intro x hx
  refine (hb' x hx).trans (max_le_max le_rfl ?_)
  exact_mod_cast Nat.div_le_div_right
    (show (polytope S).rankV (vertices S) - 1 ≤ finrank ℝ (vectorSpan ℝ (vertices S : Set E))
      by omega)

#print axioms rank_le_direction
#print axioms two_level_intrinsic_bound
end Winter
