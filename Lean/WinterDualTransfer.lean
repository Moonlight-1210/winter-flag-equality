import WinterOnlyProducts
import WinterPolarSync

/-! The polar of a centered sharp hull for the bilinear pairing used in
the synchronized coordinates is sharp. No Hilbertian norm on a product
or dual space is imposed. -/
noncomputable section
open scoped Pointwise RealInnerProductSpace Classical
open Set Module WinterPolar
namespace Winter
universe u
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem full_image (C : X ≃ₗ[ℝ] Y) {P : Set X} (hf : vectorSpan ℝ P = ⊤) :
    vectorSpan ℝ (C '' P) = ⊤ := by
  change vectorSpan ℝ (C.toLinearMap.toAffineMap '' P) = _
  rw [← AffineMap.map_vectorSpan,hf,Submodule.map_top]
  exact C.range

theorem paired_polar_extends {P : Set X} (hP : FiniteHull P) (hn : P.Nonempty)
    (hf : vectorSpan ℝ P = ⊤) (hs : ∀ x ∈ P, -x ∈ P) (he : ExtendsEffects P)
    (L : X →ₗ[ℝ] StrongDual ℝ Y) (hi : Function.Injective L)
    (hd : finrank ℝ X = finrank ℝ Y) :
    ExtendsEffects {y | ∀ x ∈ P, L x y ≤ 1} := by
  let D := EuclideanSpace ℝ (ULift.{u} (Fin (finrank ℝ Y)))
  let C : Y ≃ₗ[ℝ] D := LinearEquiv.ofFinrankEq _ _ (by simp [D,finrank_euclideanSpace])
  let l : X →ₗ[ℝ] StrongDual ℝ D :=
    { toFun := fun x => (L x).comp C.symm.toContinuousLinearEquiv.toContinuousLinearMap
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have hl (x y) : l x (C y) = L x y := by
    change L x (C.symm (C y)) = _
    rw [C.symm_apply_apply]
  have hi' : Function.Injective l := by
    intro x x' hx
    apply hi
    apply ContinuousLinearMap.ext
    intro y
    rw [← hl,← hl,hx]
  have hr : finrank ℝ X = finrank ℝ (StrongDual ℝ D) := by
    exact hd.trans (C.finrank_eq.trans (DualSpace.dimension D).symm)
  let B : X ≃ₗ[ℝ] D := (LinearEquiv.ofBijective l
    ⟨hi',(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi'⟩).trans
    (DualSpace.riesz D).symm
  have hp (x y) : ⟪B x,C y⟫ = L x y := by
    change ⟪(DualSpace.riesz D).symm (l x),C y⟫ = _
    rw [← DualSpace.riesz_apply,LinearEquiv.apply_symm_apply,hl]
  have hB : ExtendsEffects (B '' P) := he.affine_image B.toLinearMap.toAffineMap
    B.symm.toLinearMap.toAffineMap (fun _ _ => B.symm_apply_apply _)
  have hfull : affineSpan ℝ (B '' P) = ⊤ := by
    apply (AffineSubspace.direction_eq_top_iff_of_nonempty
      ((affineSpan_nonempty ℝ).mpr (hn.image B))).mp
    rw [direction_affineSpan,full_image B hf]
  have hneg : -(B '' P) = B '' P := by
    have h (z) (hz : z ∈ B '' P) : -z ∈ B '' P := by
      obtain ⟨x,hx,rfl⟩ := hz
      exact ⟨-x,hs x hx,map_neg B x⟩
    ext z
    change -z ∈ B '' P ↔ z ∈ B '' P
    exact ⟨fun h' => (neg_neg z) ▸ h (-z) h',h z⟩
  obtain ⟨S,hS⟩ := hP.image B.toLinearMap.toAffineMap
  change B '' P = _ at hS
  have hpolar : ExtendsEffects (Makai.polar (B '' P)) := by
    rw [hS,affineSpan_convexHull] at hfull
    rw [hS] at hneg hB ⊢
    exact (extendsEffects_polar_iff hfull hneg).mp hB
  have hit : C.symm '' Makai.polar (B '' P) = {y | ∀ x ∈ P, L x y ≤ 1} := by
    ext y
    rw [LinearEquiv.image_symm_eq_preimage]
    change (∀ x ∈ B '' P, ⟪x,C y⟫ ≤ 1) ↔ _
    simp only [forall_mem_image,hp,mem_ofPred_eq]
  rw [← hit]
  exact hpolar.affine_image C.symm.toLinearMap.toAffineMap C.toLinearMap.toAffineMap
    (fun _ _ => C.apply_symm_apply _)

def syncPair : (ℝ × StrongDual ℝ X × StrongDual ℝ Y) →ₗ[ℝ] StrongDual ℝ (ℝ × X × Y) where
  toFun z := (z.1 • ContinuousLinearMap.id ℝ ℝ).coprod (z.2.1.coprod z.2.2)
  map_add' := by
    intro x y
    apply ContinuousLinearMap.ext
    intro p
    change (x.1+y.1)*p.1 + (x.2.1 p.2.1 + y.2.1 p.2.1 +
      (x.2.2 p.2.2 + y.2.2 p.2.2)) =
        x.1*p.1 + (x.2.1 p.2.1+x.2.2 p.2.2) + (y.1*p.1 + (y.2.1 p.2.1+y.2.2 p.2.2))
    ring
  map_smul' := by
    intro a x
    apply ContinuousLinearMap.ext
    intro p
    change a*x.1*p.1 + (a*x.2.1 p.2.1 + a*x.2.2 p.2.2) =
      a*(x.1*p.1 + (x.2.1 p.2.1+x.2.2 p.2.2))
    ring

theorem sync_extends_polar {P : Set (ℝ × StrongDual ℝ X × StrongDual ℝ Y)}
    (hP : FiniteHull P) (hn : P.Nonempty) (hf : vectorSpan ℝ P = ⊤)
    (hs : ∀ x ∈ P, -x ∈ P) (he : ExtendsEffects P) : ExtendsEffects (polarPair P) := by
  have hd : finrank ℝ (ℝ × StrongDual ℝ X × StrongDual ℝ Y) =
      finrank ℝ (ℝ × X × Y) := by simp only [finrank_prod,DualSpace.dimension]
  have hm (z : ℝ × StrongDual ℝ X × StrongDual ℝ Y) (p : ℝ × X × Y) :
      syncPair z p = z.1*p.1 + z.2.1 p.2.1 + z.2.2 p.2.2 := by
    rw [add_assoc]
    rfl
  have hi : Function.Injective (syncPair (X := X) (Y := Y)) := by
    intro a b h
    have hh (p) := DFunLike.congr_fun h p
    simp only [hm] at hh
    refine Prod.ext ?_ (Prod.ext (ContinuousLinearMap.ext ?_) (ContinuousLinearMap.ext ?_))
    · simpa using hh (1,0,0)
    · intro x
      simpa using hh (0,x,0)
    intro y
    simpa using hh (0,0,y)
  have h := paired_polar_extends hP hn hf hs he syncPair hi hd
  simp only [hm] at h
  exact h

#print axioms paired_polar_extends
#print axioms sync_extends_polar
end Winter
