import WinterMinkowskiBody

/-! Actual exposed bottom face and both sharp extension thresholds for the
convex hull of a compact convex body and its reflected, dilated copy. -/
noncomputable section
open scoped Classical
open Set Module AffineExtension
namespace Winter.Minkowski
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {s a b : ℝ}

def hull (K : Set E) (a : ℝ) : Set (ℝ × E) :=
  convexHull ℝ (range (layer (K := K) a))

def base (K : Set E) : Set (ℝ × E) := {z | z.1 = 0 ∧ z.2 ∈ K}

theorem base_subset (K : Set E) (a : ℝ) : base K ⊆ hull K a := by
  rintro ⟨r,x⟩ ⟨h,hx⟩
  change r = 0 at h
  subst r
  exact subset_convexHull ℝ _ ⟨(false,⟨x,hx⟩),rfl⟩

theorem hull_norm {f : (ℝ × E) → ℝ} (hf : f ∈ affineSpace (ℝ × E)) {r : ℝ} :
    (∀ z ∈ hull K a, |f z| ≤ r) ↔ ∀ z : Bool × K, |f (layer a z)| ≤ r := by
  refine ⟨fun h z => h _ (subset_convexHull ℝ _ ⟨z,rfl⟩),?_⟩
  intro hb
  obtain ⟨l,c,e⟩ := hf
  have hlo : hull K a ⊆ {z | -r-c ≤ l z} := by
    refine convexHull_min ?_ (convex_halfSpace_ge l.isLinear _)
    rintro _ ⟨z,rfl⟩
    exact sub_le_iff_le_add.mpr ((abs_le.mp (hb z)).1.trans_eq (e _))
  have hhi : hull K a ⊆ {z | l z ≤ r-c} := by
    refine convexHull_min ?_ (convex_halfSpace_le l.isLinear _)
    rintro _ ⟨z,rfl⟩
    exact le_sub_iff_add_le.mpr ((e _).symm.trans_le (abs_le.mp (hb z)).2)
  intro z hz
  rw [e,abs_le]
  exact ⟨sub_le_iff_le_add.mp (hlo hz),le_sub_iff_add_le.mp (hhi hz)⟩

theorem nonneg_height {z : ℝ × E} (hz : z ∈ hull K a) : 0 ≤ z.1 := by
  have h : hull K a ⊆ {z | (0:ℝ) ≤ LinearMap.fst ℝ ℝ E z} := by
    refine convexHull_min ?_ (convex_halfSpace_ge (LinearMap.fst ℝ ℝ E).isLinear _)
    rintro _ ⟨⟨j,x⟩,rfl⟩
    cases j <;> simp [layer]
  exact h hz

theorem exposed (hk : Convex ℝ K) (hf : IsCompact K) (ha : 1 ≤ a) :
    IsExposed ℝ (hull K a) (base K) := by
  rintro ⟨p,hp⟩
  refine ⟨-ContinuousLinearMap.fst ℝ ℝ E,?_⟩
  ext z
  change (z.1 = 0 ∧ z.2 ∈ K) ↔ z ∈ hull K a ∧ ∀ y ∈ hull K a, -y.1 ≤ -z.1
  constructor
  · rintro ⟨h,hz⟩
    exact ⟨base_subset K a ⟨h,hz⟩,fun y hy => neg_le_neg (h.trans_le (nonneg_height hy))⟩
  rintro ⟨hz,hm⟩
  have he : z.1 = 0 := le_antisymm
    ((neg_le_neg_iff.mp (hm p (base_subset _ _ hp))).trans_eq hp.1) (nonneg_height hz)
  refine ⟨he,?_⟩
  by_contra hn
  obtain ⟨l,b,hl,hb⟩ := geometric_hahn_banach_point_closed hk hf.isClosed hn
  obtain ⟨x,_,hmax⟩ := hf.exists_isMaxOn ⟨_,hp.2⟩ l.continuous.continuousOn
  let g : ℝ × E →ₗ[ℝ] ℝ :=
    l.toLinearMap.comp (LinearMap.snd ℝ ℝ E) + (b+a*l x) • LinearMap.fst ℝ ℝ E
  have h : hull K a ⊆ {y | b ≤ g y} := by
    refine convexHull_min ?_ (convex_halfSpace_ge g.isLinear _)
    rintro _ ⟨⟨j,y⟩,rfl⟩
    change b ≤ g (layer a (j,y))
    cases j
    · simpa [g,layer] using (hb _ y.property).le
    simp [g,layer]
    have hy : l y ≤ l x := hmax y.property
    nlinarith [mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ a)]
  have hh : b ≤ g z := h hz
  exact hl.not_ge (by simpa [g,he] using hh)

variable [FiniteDimensional ℝ E]

theorem endpoints (hf : IsCompact K) (hn : K.Nontrivial) :
    ∃ u ∈ onBody K, (∀ x, |u x| ≤ 1) ∧ ∃ x y, u x = 1 ∧ u y = -1 := by
  obtain ⟨p,hp,q,hq,hne⟩ := hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.mpr hne)
  rw [map_sub] at hl
  obtain ⟨x,hx,hmax⟩ := hf.exists_isMaxOn ⟨_,hp⟩ l.continuous_of_finiteDimensional.continuousOn
  obtain ⟨y,hy,hmin⟩ := hf.exists_isMinOn ⟨_,hp⟩ l.continuous_of_finiteDimensional.continuousOn
  have hd : 0 < l x - l y := by
    have h1 : l p ≤ l x := hmax hp
    have h2 : l y ≤ l q := hmin hq
    linarith
  let u : Func K := fun z => (2*l z-l x-l y)/(l x-l y)
  refine ⟨u,⟨(2/(l x-l y)) • l,(-l x-l y)/(l x-l y),?_⟩,?_,⟨x,hx⟩,⟨y,hy⟩,?_,?_⟩
  · intro z
    simp only [u,LinearMap.smul_apply,smul_eq_mul]
    ring
  · intro z
    unfold u
    rw [abs_le,le_div_iff₀ hd,div_le_iff₀ hd]
    have hm : l y ≤ l z := hmin z.property
    have hM : l z ≤ l x := hmax z.property
    constructor <;> linarith
  · change (2*l x-l x-l y)/(l x-l y) = 1
    rw [div_eq_iff hd.ne']
    ring
  change (2*l y-l x-l y)/(l x-l y) = -1
  rw [div_eq_iff hd.ne']
  ring

theorem unrestricted (hf : IsCompact K) (hn : K.Nontrivial) (ha : 1 ≤ a) :
    (∃ R, Section (onBody K) (double (onBody K) a) bottom univ R b) ↔ a ≤ b := by
  obtain ⟨u,hu,hb,x,y,hx,hy⟩ := endpoints hf hn
  refine ⟨fun ⟨_,h⟩ => lower h hu hb hx hy,?_⟩
  intro h
  have hh := reflection (onBody K) ha
  exact ⟨_,hh.mem,hh.restrict,fun v hv r hr hvr z hz =>
    (hh.bound v hv r hr hvr z hz).trans (mul_le_mul_of_nonneg_right h hr)⟩

theorem both_thresholds (hk : Convex ℝ K) (hf : IsCompact K) (hn : K.Nontrivial)
    (ha : 1 ≤ a) (hs : 1 ≤ s) :
    IsExposed ℝ (hull K a) (base K) ∧
    ((∃ R, Section (onBody K) (double (onBody K) a) bottom univ R b) ↔ a ≤ b) ∧
    ((∃ R, Section (onBody K) (double (onBody K) a) bottom univ R (cost s a) ∧ R 1 = 1) ↔
      ∃ c, GeometricCenter K c s) :=
  ⟨exposed hk hf ha,unrestricted hf hn ha,geometric_sharp hk hf hn.nonempty hs ha⟩

#print axioms hull_norm
#print axioms both_thresholds
end Winter.Minkowski
