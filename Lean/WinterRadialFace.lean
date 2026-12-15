import WinterAllFaces

/-! Minimal faces and strict separation at the scale of the unit ball. -/
noncomputable section
open scoped Classical Pointwise
open Set
namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K F : Set E} {p q x y v : E}

/-- Any two faces containing a pair whose difference belongs to K
must meet. No full-dimensionality or topology is used in this definition. -/
def FaceGap (K : Set E) : Prop :=
  ∀ ⦃F G : Set E⦄, Convex ℝ F → IsExtreme ℝ K F → Convex ℝ G → IsExtreme ℝ K G →
    ∀ ⦃x⦄, x ∈ F → ∀ ⦃y⦄, y ∈ G → x-y ∈ K → (F ∩ G).Nonempty

def RadialFace (K : Set E) (p : E) : Set E :=
  {q ∈ K | ∃ t : ℝ, 0 < t ∧ p + t • (p-q) ∈ K}

theorem radial_self (hp : p ∈ K) : p ∈ RadialFace K p :=
  ⟨hp,1,zero_lt_one,by simpa using hp⟩

theorem radial_shrink (hk : Convex ℝ K) (hp : p ∈ K)
    {t s : ℝ} (ht : 0 < t) (h : p+t • (p-q) ∈ K) (hs : 0 ≤ s) (he : s ≤ t) :
    p+s • (p-q) ∈ K := by
  have hm := hk hp h (sub_nonneg.mpr ((div_le_one ht).mpr he)) (div_nonneg hs ht.le)
    (sub_add_cancel 1 (s/t))
  rwa [sub_smul,one_smul,smul_add,smul_smul,div_mul_cancel₀ _ ht.ne',
    ← add_assoc,sub_add_cancel] at hm

theorem radial_common (hk : Convex ℝ K) (hp : p ∈ K) (hq : q ∈ K)
    (hx : x ∈ RadialFace K p) (hy : y ∈ RadialFace K q) :
    ∃ t : ℝ, 0 < t ∧ p+t • (p-x) ∈ K ∧ q+t • (q-y) ∈ K := by
  obtain ⟨_,a,ha,ea⟩ := hx
  obtain ⟨_,b,hb,eb⟩ := hy
  have ht := lt_min ha hb
  exact ⟨min a b,ht,radial_shrink hk hp ha ea ht.le (min_le_left _ _),
    radial_shrink hk hq hb eb ht.le (min_le_right _ _)⟩

theorem radial_convex (hk : Convex ℝ K) (hp : p ∈ K) : Convex ℝ (RadialFace K p) := by
  intro x hx y hy a b ha hb he
  obtain ⟨t,ht,h1,h2⟩ := radial_common hk hp hp hx hy
  refine ⟨hk hx.1 hy.1 ha hb he,t,ht,?_⟩
  have eq : p + t • (p - (a • x + b • y)) =
      a • (p+t • (p-x)) + b • (p+t • (p-y)) := by
    rw [show b = 1-a from by linarith]
    module
  rw [eq]
  exact hk h1 h2 ha hb he

theorem radial_extreme (hk : Convex ℝ K) : IsExtreme ℝ K (RadialFace K p) := by
  refine ⟨fun _ hx => hx.1,?_⟩
  rintro x hx y hy z ⟨_,t,ht,hm⟩ ⟨a,b,ha,hb,he,rfl⟩
  have hh : 0 < 1 + t*b := by positivity
  refine ⟨hx,t*a/(1+t*b),by positivity,?_⟩
  have hv := hk hm hy (show (0:ℝ) ≤ 1/(1+t*b) by positivity)
    (show 0 ≤ t*b/(1+t*b) by positivity) (by rw [← add_div,div_self hh.ne'])
  convert hv using 1
  apply_fun ((1+t*b) • ·) using smul_right_injective E hh.ne'
  dsimp only
  rw [smul_add,smul_smul,mul_div_cancel₀ _ hh.ne',smul_add (1+t*b) ((1/(1+t*b)) • _),
    smul_smul,smul_smul,mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ hh.ne']
  rw [show b = 1-a from by linarith]
  module

theorem radial_minimal (hf : IsExtreme ℝ K F) (hp : p ∈ F) :
    RadialFace K p ⊆ F := by
  rintro x ⟨hx,t,ht,h⟩
  have he : 0 < t+1 := by positivity
  apply hf.left_mem_of_mem_openSegment hx h hp
  refine ⟨t/(t+1),1/(t+1),by positivity,by positivity,by rw [← add_div,div_self he.ne'],?_⟩
  apply_fun ((t+1) • ·) using smul_right_injective E he.ne'
  dsimp only
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ he.ne',mul_div_cancel₀ _ he.ne']
  module

theorem FaceGap.radial (h : FaceGap K) (hk : Convex ℝ K)
    (hp : p ∈ K) (hq : q ∈ K) (he : p-q ∈ K) :
    (RadialFace K p ∩ RadialFace K q).Nonempty :=
  h (radial_convex hk hp) (radial_extreme hk) (radial_convex hk hq) (radial_extreme hk)
    (radial_self hp) (radial_self hq) he

#print axioms radial_convex
#print axioms radial_extreme
#print axioms FaceGap.radial
end Winter
