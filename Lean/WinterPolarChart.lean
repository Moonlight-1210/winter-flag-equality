import WinterPolarFactor
import WinterEuclidean

/-!
Polar product blocks in actual split primal coordinates. The sup norm on
the product need not come from an inner product. The Euclidean model used
for polarity is auxiliary, and disappears from the obstruction theorem.
-/
noncomputable section
open Set Module WinterPolar WinterSlices
open scoped Classical Pointwise RealInnerProductSpace
namespace Winter.PolarFactor
open Makai DualSpace
variable {U E F : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set (ℝ × StrongDual ℝ E)} {L : Set (ℝ × StrongDual ℝ F)}

def blockPolar (K : Set (ℝ × StrongDual ℝ E)) : Set (ℝ × E) :=
  {x | ∀ z ∈ K, z.1*x.1 + z.2 x.2 ≤ 1}

def toHilbert (C : U ≃ₗ[ℝ] ℝ × E) : (ℝ × StrongDual ℝ E) ≃ₗ[ℝ] U :=
  (DualSpace.transpose C).trans (riesz U).symm

theorem pairing (C : U ≃ₗ[ℝ] ℝ × E) (z : ℝ × StrongDual ℝ E) (y : U) :
    ⟪toHilbert C z,y⟫ = z.1*(C y).1 + z.2 (C y).2 := by
  rw [← riesz_apply,toHilbert,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem blockPolar_eq (C : U ≃ₗ[ℝ] ℝ × E) (K : Set (ℝ × StrongDual ℝ E)) :
    blockPolar K = C '' polar (toHilbert C '' K) := by
  ext x
  constructor
  · intro hx
    refine ⟨C.symm x,?_,C.apply_symm_apply x⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [pairing,C.apply_symm_apply]
    exact hx z hz
  rintro ⟨y,hy,rfl⟩ z hz
  rw [← pairing]
  exact hy _ (mem_image_of_mem _ hz)

theorem primal_eq (C : U ≃ₗ[ℝ] ℝ × E) (hk : Hanner K) :
    primal (blockPolar K) = K := by
  have hK : Hanner (toHilbert C '' K) :=
    hk.linear_image (toHilbert C).toLinearMap (toHilbert C).injective
  have hp := bipolar (HannerFace.of_hanner hK).convex hK.central.compact.isClosed hK.central.zero
  ext z
  refine ⟨fun hz => ?_,fun hz x hx => hx z hz⟩
  have hm : toHilbert C z ∈ polar (polar (toHilbert C '' K)) := by
    intro y hy
    rw [real_inner_comm,pairing]
    apply hz (C y)
    rw [blockPolar_eq C]
    exact mem_image_of_mem C hy
  rw [hp] at hm
  exact (toHilbert C).injective.mem_set_image.mp hm

theorem top_vertex_aux {P T : Set U} (ht : T ⊆ P) (hs : Submodule.span ℝ T = ⊤)
    (v : U) (hv : v ∈ polar P) (he : ∀ x ∈ T, ⟪x,v⟫ = 1) :
    IsExposed ℝ (polar P) {v} := by
  have hh : PolarFlags.dual (polar P) T = {v} := by
    ext w
    constructor
    · intro hw
      exact (Represents.full hs).unique Submodule.mem_top Submodule.mem_top
        (fun x hx => (hw.2 x hx).trans (he x hx).symm)
    intro hw
    obtain rfl : w = v := hw
    exact ⟨hv,he⟩
  rw [← hh]
  exact PolarFlags.exposed rfl ht

private theorem span_image {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V ≃ₗ[ℝ] W)
    {T : Set V} (hs : Submodule.span ℝ T = ⊤) : Submodule.span ℝ (f '' T) = ⊤ := by
  change Submodule.span ℝ (f.toLinearMap '' T) = _
  rw [← Submodule.map_span,hs,Submodule.map_top,f.range]

theorem top_vertex (C : U ≃ₗ[ℝ] ℝ × E)
    (hb : ∀ z ∈ K, z.1 ≤ 1) (hs : Submodule.span ℝ {z ∈ K | z.1 = 1} = ⊤) :
    IsExposed ℝ (blockPolar K) {(1,0)} := by
  let v := C.symm (1,0)
  have hc (z : ℝ × StrongDual ℝ E) : ⟪toHilbert C z,v⟫ = z.1 := by
    simp [pairing,v]
  have hv : v ∈ polar (toHilbert C '' K) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hc]; exact hb z hz
  have hh := top_vertex_aux (P := toHilbert C '' K) (image_mono (fun z hz => hz.1))
    (span_image (toHilbert C) hs) v hv (by
      rintro _ ⟨z,hz,rfl⟩
      rw [hc,hz.2])
  rw [blockPolar_eq C]
  simpa [v] using WinterPolar.exposed_equiv C hh


abbrev Hilbert (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (finrank ℝ (ℝ × E)))

def chart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Hilbert E ≃ₗ[ℝ] (ℝ × E) :=
  LinearEquiv.ofFinrankEq _ _ (by simp [Hilbert])

/-- A true product representation of the polar block in the height
coordinates used for the two-square obstruction. -/
theorem product_chart (hk : Hanner K) (hnk : ¬ ProductShape K)
    (hrk : 1 < finrank ℝ (ℝ × E)) (hbk : ∀ z ∈ K, z.1 ≤ 1)
    (hsk : Submodule.span ℝ {z ∈ K | z.1 = 1} = ⊤) :
    ∃ (X Y : Submodule ℝ (Hilbert E)) (e : (X × Y) ≃ₗ[ℝ] (ℝ × E))
      (S : Finset X) (T : Finset Y), ProductBlock (blockPolar K) e S T := by
  let C := chart E
  let d := toHilbert C
  have h' : Hanner (d '' K) := hk.linear_image d.toLinearMap d.injective
  have hf : Submodule.span ℝ (d '' K) = ⊤ := by
    apply span_image
    apply top_unique
    rw [← hsk]
    exact Submodule.span_mono fun _ hz => hz.1
  have hr : 1 < finrank ℝ (Hilbert E) := by rw [C.finrank_eq]; exact hrk
  have hn : ¬ ProductShape (d '' K) := by
    intro hh
    apply hnk
    have hi := hh.image d.symm.toLinearMap.toAffineMap d.toLinearMap.toAffineMap
      (fun x _ => d.apply_symm_apply x)
    change ProductShape (d.symm '' (d '' K)) at hi
    simpa [Set.image_image] using hi
  have hv := top_vertex C hbk hsk
  rw [blockPolar_eq C] at hv ⊢
  exact block C h' hf hr hn hv

/-- Two nonproduct Hanner blocks of dimension at least two cannot have
a synchronized polar with the extension property. No dual decomposition
or independent square data are supplied by the caller. -/
theorem two_hanner_obstruction
    (hk : Hanner K) (hnk : ¬ ProductShape K)
    (hrk : 1 < finrank ℝ (ℝ × E)) (hbk : ∀ z ∈ K, z.1 ≤ 1)
    (hsk : Submodule.span ℝ {z ∈ K | z.1 = 1} = ⊤)
    (hl : Hanner L) (hnl : ¬ ProductShape L)
    (hrl : 1 < finrank ℝ (ℝ × F)) (hbl : ∀ z ∈ L, z.1 ≤ 1)
    (hsl : Submodule.span ℝ {z ∈ L | z.1 = 1} = ⊤) :
    ¬ ExtendsEffects (polarPair (sync K L)) := by
  obtain ⟨X,Y,e,S,T,hA⟩ := product_chart hk hnk hrk hbk hsk
  obtain ⟨Z,W,g,M,N,hB⟩ := product_chart hl hnl hrl hbl hsl
  have h := two_product_polars hA hB
  rwa [primal_eq (chart E) hk,primal_eq (chart F) hl] at h

#print axioms primal_eq
#print axioms top_vertex
#print axioms product_chart
#print axioms two_hanner_obstruction
end Winter.PolarFactor


