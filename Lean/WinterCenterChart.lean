import WinterSyncCenter
import WinterCentered
import WinterTopSpan

/-! Centering one full block for the common-height dual obstruction. -/

noncomputable section
open Set Module WinterSlices
namespace Winter

/-- Send the old bottom to height one and the old top to height minus one. -/
def flipHeight : ℝ ≃ᵃ[ℝ] ℝ where
  toFun t := 1 - 2*t
  invFun t := (1-t)/2
  left_inv t := by ring
  right_inv t := by ring
  linear := {
    toFun := fun t => -2*t
    invFun := fun t => -t/2
    left_inv := by intro t; ring
    right_inv := by intro t; ring
    map_add' := by intros; ring
    map_smul' := by intros; simp only [smul_eq_mul,RingHom.id_apply]; ring }
  map_vadd' := by
    intro p v
    change 1-2*(v+p) = -2*v+(1-2*p)
    ring

@[simp] theorem flipHeight_apply (t : ℝ) : flipHeight t = 1-2*t := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set (ℝ × E)}

private def dualCoords (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] : X ≃ₗ[ℝ] StrongDual ℝ X :=
  (LinearEquiv.ofFinrankEq X (X →ₗ[ℝ] ℝ)
    (by rw [finrank_linearMap ℝ ℝ X ℝ,finrank_self,mul_one])).trans
    LinearMap.toContinuousLinearMap

theorem center_chart (hk : Layered K) (hc : HasCenter K) (hH : HannerFace K)
    (hn : ¬ ProductShape K) (hU : vectorSpan ℝ (cut K 0) = ⊤) :
    ∃ d : E ≃ᵃ[ℝ] StrongDual ℝ E,
      let A := (flipHeight.prodCongr d) '' K
      Hanner A ∧ ¬ ProductShape A ∧ (∀ z ∈ A, z.1 ≤ 1) ∧
        Submodule.span ℝ {z ∈ A | z.1 = 1} = ⊤ := by
  obtain ⟨a,ha⟩ := hk.center_height hc
  let d := (AffineEquiv.constVAdd ℝ E (-((1/2:ℝ) • a))).trans (dualCoords E).toAffineEquiv
  let f := flipHeight.prodCongr d
  have hd (x : E) : d (a-x) = -d x := by
    change dualCoords E (-((1/2:ℝ) • a) + (a-x)) = -dualCoords E (-((1/2:ℝ) • a) + x)
    rw [← map_neg]
    congr 1
    module
  refine ⟨d,?_,?_,?_,top_spans hk.both.1 hU f (fun _ => rfl)⟩
  · have h := hH.affine_image f.toAffineMap f.symm.toAffineMap (fun x _ => f.symm_apply_apply x)
    apply h.centered
    rintro _ ⟨⟨t,x⟩,hx,rfl⟩
    refine ⟨(1-t,a-x),ha t x hx,?_⟩
    exact Prod.ext (show 1-2*(1-t) = -(1-2*t) by ring) (hd x)
  · intro hp
    apply hn
    have hi := hp.image f.symm.toAffineMap f.toAffineMap (fun x _ => f.apply_symm_apply x)
    change ProductShape (f.symm '' (f '' K)) at hi
    simpa [image_image] using hi
  rintro _ ⟨⟨t,x⟩,hx,rfl⟩
  change 1-2*t ≤ 1
  linarith [(hk.decompose hx).1.1]

#print axioms center_chart
end Winter
