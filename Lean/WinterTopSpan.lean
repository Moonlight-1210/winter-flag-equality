import WinterSlices

/-!
A full-dimensional bottom section becomes a linearly spanning height-one
layer under the indicated affine change of coordinates.
-/
noncomputable section
open Set
namespace WinterSlices
variable {E G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G]

theorem top_spans {K : Set (ℝ × E)} (hn : (cut K 0).Nonempty)
    (hf : vectorSpan ℝ (cut K 0) = ⊤) (f : (ℝ × E) ≃ᵃ[ℝ] (ℝ × G))
    (he : ∀ p, (f p).1 = 1-2*p.1) :
    Submodule.span ℝ {z ∈ f '' K | z.1 = 1} = ⊤ := by
  obtain ⟨x,hx⟩ := hn
  let U := Submodule.span ℝ {z ∈ f '' K | z.1 = 1}
  let a := f (0,x)
  have h₁ : a.1 = 1 := by simp [a,he]
  have hm (z : E) (hz : z ∈ cut K 0) : f (0,z) ∈ U :=
    Submodule.subset_span ⟨mem_image_of_mem _ hz,by simp [he]⟩
  let L := f.linear.toLinearMap.comp (LinearMap.inr ℝ ℝ E)
  have hL (z : E) : L (z-x) = f (0,z) - a := by
    have h := f.toAffineMap.linearMap_vsub (0,z) (0,x)
    change f.linear (((0:ℝ),z) - (0,x)) = _ at h
    rw [Prod.mk_sub_mk,sub_zero] at h
    exact h
  have hs : vectorSpan ℝ (cut K 0) ≤ U.comap L := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hx,Submodule.span_le]
    rintro _ ⟨z,hz,rfl⟩
    change L (z-x) ∈ U
    rw [hL]
    exact U.sub_mem (hm z hz) (hm x hx)
  rw [hf] at hs
  have h0 (y : G) : ((0:ℝ),y) ∈ U := by
    obtain ⟨⟨t,z⟩,hp⟩ := f.surjective (1,y+a.2)
    have ht := he (t,z)
    rw [hp] at ht
    change 1 = 1-2*t at ht
    obtain rfl : t = 0 := by linarith
    have hh : L (z-x) ∈ U := hs Submodule.mem_top
    rw [hL,hp] at hh
    have hh' : ((1:ℝ),y+a.2)-a = (0,y) := Prod.ext (by simp [h₁]) (by simp)
    rwa [hh'] at hh
  apply top_unique
  rintro ⟨t,y⟩ _
  have hsum : t • a + ((0:ℝ),y - t • a.2) = (t,y) :=
    Prod.ext (by simp [h₁]) (by simp)
  rw [← hsum]
  exact U.add_mem (U.smul_mem t (hm x hx)) (h0 _)

#print axioms top_spans
end WinterSlices


