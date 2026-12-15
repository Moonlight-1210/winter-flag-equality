import WinterCartesian
import WinterPropagation
import WinterRowPair

/-! Over a product facet, the two-level condition alone forces the
opposite layer to split in the same coordinates. If affine extension
fails across this facet, it already fails on a proper subface. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud

variable {L : Type*} {A : Cloud L} {S F T : Finset L} {b x y : L}

private theorem difference (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F) :
    ∃ ψ : (F → ℝ) →ₗ[ℝ] ℝ, ∀ u ∈ A.V, ψ (fun i : F => u i) = u x - u y := by
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective
    (A.restriction F).rangeRestrict (A.restriction F).range_rangeRestrict
  let θ := (atLabel x - atLabel y).comp (A.V.subtype.comp g)
  obtain ⟨ψ,hψ⟩ := θ.exists_extend
  refine ⟨ψ,fun u hu => ?_⟩
  let w := A.rep F u hu
  change ψ ((A.Space F).subtype w) = _
  rw [← LinearMap.comp_apply,hψ]
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  exact ht.equal_diff hf hx hxf hy hyf (g w).property hu (fun i hi =>
    congrArg (fun a : A.Space F => a.val ⟨i,hi⟩) (LinearMap.congr_fun hg w))

theorem Partners.top_splice (p : A.Partners F b T) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (hx : x ∈ S \ F) (hy : y ∈ S \ F) :
    ∃ z ∈ S \ F, ∀ u, A.Coord S u →
      (Varies T u → u z = u x) ∧ (¬ Varies T u → u z = u y) := by
  obtain ⟨ψ,hψ⟩ := difference ht hf hx hy
  choose! f hmem hmatch using p.matchLabel
  let π : Func L →ₗ[ℝ] (F → ℝ) :=
    { toFun u i := u (f i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let φ := atLabel y + ψ.comp π
  have e (u : Func L) : φ u = u y + ψ (fun i : F => u (f i)) := rfl
  have same (u) (hu : A.Coord S u) :
      (Varies T u → φ u = u x) ∧ (¬ Varies T u → φ u = u y) := by
    rw [e]
    constructor
    · intro hv
      have he (i : F) : u (f i) = u i :=
        (hmatch i i.property u hu.1 (fun i hi => hu.2 i (hf.1.1 hi)) hv).symm
      rw [funext he,hψ u hu.1]
      ring
    intro hn
    have he (i : F) : u (f i) = u b :=
      by_contra fun ne => hn ⟨_,hmem i i.property,b,p.base,ne⟩
    have h := hψ (u b • (1 : Func L)) (A.V.smul_mem _ A.unit)
    simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,sub_self] at h
    rw [funext he,h,add_zero]
  have h1 : φ 1 = 1 := (same 1 ⟨A.unit,fun _ _ => Or.inr rfl⟩).2
    (by rintro ⟨i,_,j,_,hne⟩; exact hne rfl)
  obtain ⟨hx',_⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy',_⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨z,hz,hval⟩ := ht.realize ⟨x,hx'⟩ φ (by
    intro u _ hu
    have he : (fun i : F => u (f i)) = 0 :=
      funext fun i => hu _ (hf.1.1 (p.sub (hmem i i.property)))
    rw [e,he,map_zero,hu _ hy',add_zero]) h1 (by
      intro u hu
      by_cases hv : Varies T u
      · rw [(same u hu).1 hv]
        exact hu.2 x hx'
      rw [(same u hu).2 hv]
      exact hu.2 y hy')
  refine ⟨z,Finset.mem_sdiff.mpr ⟨hz,?_⟩,fun u hu => by rw [← hval u hu.1]; exact same u hu⟩
  obtain ⟨g,hg,h0,hg1⟩ := ht hf
  have hgb : A.Coord S g := ⟨hg,fun i hi => if h : i ∈ F then Or.inl (h0 _ h)
    else Or.inr (hg1 _ hi h)⟩
  have hn : ¬ Varies T g := by
    rintro ⟨i,hi,j,hj,hne⟩
    exact hne ((h0 i (p.sub hi)).trans (h0 j (p.sub hj)).symm)
  intro h
  exact zero_ne_one (((h0 _ h).symm.trans (hval _ hg).symm).trans
    (((same g hgb).2 hn).trans (hg1 y hy' (Finset.mem_sdiff.mp hy).2)))

#print axioms Partners.top_splice
end Winter.Cloud
