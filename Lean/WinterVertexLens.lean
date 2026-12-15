import WinterRadialFace

/-! At a vertex of a body with the disjoint face gap, intersection with
the unit translate is exactly a translated half-size copy of the body. -/
noncomputable section
open scoped Classical Pointwise
open Set
namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {p q x y v : E}

def vertexLens (K : Set E) (v : E) := {x | x ∈ K ∧ x-v ∈ K}

theorem opposite_extreme (hs : ∀ x ∈ K, -x ∈ K) (hv : v ∈ K.extremePoints ℝ) :
    -v ∈ K.extremePoints ℝ := by
  refine ⟨hs _ hv.1,?_⟩
  intro x hx y hy he
  apply neg_injective
  rw [neg_neg]
  apply hv.2 (hs _ hx) (hs _ hy)
  obtain ⟨a,b,ha,hb,h,e⟩ := he
  exact ⟨a,b,ha,hb,h,by rw [smul_neg,smul_neg,← neg_add,e,neg_neg]⟩

theorem FaceGap.radial_vertex (h : FaceGap K) (hk : Convex ℝ K)
    (hv : v ∈ K.extremePoints ℝ) (hp : p ∈ K) (he : p-v ∈ K) :
    v ∈ RadialFace K p := by
  obtain ⟨z,hz,hz'⟩ := h.radial hk hp hv.1 he
  have ez : z = v := radial_minimal (isExtreme_singleton.mpr hv) (mem_singleton _) hz'
  exact ez ▸ hz

theorem FaceGap.lens_extreme (h : FaceGap K) (hk : Convex ℝ K)
    (hs : ∀ x ∈ K, -x ∈ K) (hv : v ∈ K.extremePoints ℝ)
    (hx : x ∈ (vertexLens K v).extremePoints ℝ) : (2:ℝ) • x - v ∈ K := by
  obtain ⟨h1,h2⟩ := hx.1
  obtain ⟨w,hw,hw'⟩ := h.radial hk h1 h2 (by rw [sub_sub_cancel]; exact hv.1)
  have hh := h.radial_vertex hk hv h1 h2
  have hh' := h.radial_vertex hk (opposite_extreme hs hv) h2
    (by rw [sub_neg_eq_add,sub_add_cancel]; exact h1)
  let y := (1/2:ℝ) • v + (1/2:ℝ) • w
  have hy : y ∈ RadialFace K x :=
    radial_convex hk h1 hh hw (by norm_num) (by norm_num) (by norm_num)
  have hy' : y-v ∈ RadialFace K (x-v) := by
    rw [show y-v = (1/2:ℝ) • (-v) + (1/2:ℝ) • w by unfold y; module]
    exact radial_convex hk h2 hh' hw' (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t,ht,ha,hb⟩ := radial_common hk h1 h2 hy hy'
  have he : y ∈ RadialFace (vertexLens K v) x := by
    refine ⟨⟨hy.1,hy'.1⟩,t,ht,ha,?_⟩
    rwa [show x + t • (x-y) - v = x-v + t • (x-v-(y-v)) by module]
  have eq : y = x := radial_minimal (isExtreme_singleton.mpr hx) (mem_singleton _) he
  rw [← eq,show (2:ℝ) • y - v = w by unfold y; module]
  exact hw.1

theorem FaceGap.lens [FiniteDimensional ℝ E] (h : FaceGap K) (hk : Convex ℝ K)
    (hc : IsCompact K) (hs : ∀ x ∈ K, -x ∈ K) (hv : v ∈ K.extremePoints ℝ)
    (hx : x ∈ K) (hy : x-v ∈ K) : (2:ℝ) • x - v ∈ K := by
  have hvx : Convex ℝ (vertexLens K v) := by
    rintro a ⟨ha,ha'⟩ b ⟨hb,hb'⟩ t s ht hs' he
    refine ⟨hk ha hb ht hs' he,?_⟩
    have e : t • a + s • b - v = t • (a-v) + s • (b-v) := by
      rw [show s = 1-t by linarith]
      module
    rw [e]
    exact hk ha' hb' ht hs' he
  have hcp : IsCompact (vertexLens K v) :=
    hc.inter_right (hc.isClosed.preimage (continuous_id.sub continuous_const))
  let R := {y | (2:ℝ) • y - v ∈ K}
  have hr : Convex ℝ R := by
    intro a ha b hb t s ht hs' he
    change (2:ℝ) • (t • a + s • b) - v ∈ K
    rw [show (2:ℝ) • (t • a + s • b) - v = t • ((2:ℝ) • a-v) + s • ((2:ℝ) • b-v) by
      rw [show s = 1-t by linarith]; module]
    exact hk ha hb ht hs' he
  have hr' : IsClosed R := hc.isClosed.preimage
    ((continuous_const.smul continuous_id).sub continuous_const)
  have hsub : (vertexLens K v).extremePoints ℝ ⊆ R :=
    fun _ hz => h.lens_extreme hk hs hv hz
  have hx' : x ∈ vertexLens K v := ⟨hx,hy⟩
  rw [← closure_convexHull_extremePoints hcp hvx] at hx'
  exact closure_minimal (convexHull_min hsub hr) hr' hx'

#print axioms FaceGap.lens_extreme
#print axioms FaceGap.lens
end Winter
