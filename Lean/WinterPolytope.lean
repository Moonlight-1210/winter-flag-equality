import WinterCloud
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section
open scoped Classical
open AffineExtension Set
namespace Winter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affineSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (E → ℝ) where
  carrier := {f | ∃ g : E →ₗ[ℝ] ℝ, ∃ c : ℝ, ∀ x, f x = g x + c}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨g,c,h⟩ ⟨g',c',h'⟩
    exact ⟨g+g',c+c',fun x => by simp [h,h']; ring⟩
  smul_mem' := by
    rintro a _ ⟨g,c,h⟩
    exact ⟨a • g,a*c,fun x => by simp [h,mul_add]⟩

def vertices (S : Finset E) : Finset E :=
  (S.finite_toSet.subset (extremePoints_convexHull_subset (𝕜 := ℝ))).toFinset

@[simp] theorem mem_vertices {S : Finset E} {x : E} :
    x ∈ vertices S ↔ x ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ := by
  simp [vertices]

theorem vertex_exposed {S : Finset E} {x : E} (hx : x ∈ vertices S) :
    ∃ u ∈ affineSpace E, u x = 0 ∧ ∀ y ∈ vertices S, y ≠ x → 0 < u y := by
  let B : Set E := (S : Set E) \ {x}
  have hs : B ⊆ convexHull ℝ (S : Set E) \ {x} :=
    fun y hy => ⟨subset_convexHull ℝ _ hy.1,hy.2⟩
  have hn : x ∉ convexHull ℝ B := by
    intro h
    exact ((convex_convexHull ℝ (S : Set E)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp
      (mem_vertices.mp hx)).2 (convexHull_mono hs h)
  have hf : B.Finite := S.finite_toSet.sdiff
  obtain ⟨g,c,hg,hc⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ B) (hf.isCompact_convexHull ℝ).isClosed hn
  refine ⟨fun z => g z - g x,⟨g.toLinearMap,-g x,by simp [sub_eq_add_neg]⟩,sub_self _,?_⟩
  intro y hy hne
  have hy' : y ∈ B := ⟨extremePoints_convexHull_subset (mem_vertices.mp hy),hne⟩
  exact sub_pos.mpr (hg.trans (hc y (subset_convexHull ℝ B hy')))

/-- An arbitrary finite generating family, with redundant points removed by
taking actual extreme points of its real convex hull. -/
def polytope (S : Finset E) : Cloud E where
  V := affineSpace E
  unit := ⟨0,1,by simp⟩
  P := vertices S
  exposed _ := vertex_exposed

theorem effect_on_hull {S : Finset E} {u : E → ℝ} (hu : u ∈ affineSpace E) :
    Effect S u ↔ ∀ x ∈ convexHull ℝ (S : Set E), 0 ≤ u x ∧ u x ≤ 1 := by
  constructor
  · rintro he x hx
    obtain ⟨g,c,h⟩ := hu
    have hlo : convexHull ℝ (S : Set E) ⊆ {z | -c ≤ g z} :=
      convexHull_min (fun z hz => show -c ≤ g z by linarith [(he z hz).1,h z])
        (convex_halfSpace_ge g.isLinear (-c))
    have hhi : convexHull ℝ (S : Set E) ⊆ {z | g z ≤ 1-c} :=
      convexHull_min (fun z hz => show g z ≤ 1-c by linarith [(he z hz).2,h z])
        (convex_halfSpace_le g.isLinear (1-c))
    constructor <;> linarith [show -c ≤ g x from hlo hx,show g x ≤ 1-c from hhi hx,h x]
  exact fun h x hx => h x (subset_convexHull ℝ _ hx)

theorem geometric_lift {S F Q : Finset E} (hc : (polytope S).model.Cover)
    (hr : (polytope S).Reached Q) (h : (polytope S).MaxFace F Q)
    {u : E → ℝ} (hu : u ∈ affineSpace E) (hb : ∀ i ∈ F, u i = 0 ∨ u i = 1) :
    ∃ v ∈ affineSpace E, (∀ i ∈ F, v i = u i) ∧
      (∀ x ∈ convexHull ℝ (Q : Set E), 0 ≤ v x ∧ v x ≤ 1) ∧
      ∀ x ∈ Q, v x = 0 ∨ v x = 1 := by
  let A := polytope S
  obtain ⟨c,ht⟩ := A.lift_binary hc hr h hu hb
  let v := u + c • A.slack F Q
  have hv : v ∈ affineSpace E := A.V.add_mem hu (A.V.smul_mem _ (A.sl h).1)
  refine ⟨v,hv,fun i hi => by simp [v,(A.sl h).2.1 i hi],(effect_on_hull hv).mp ?_,ht⟩
  intro i hi
  rcases (show v i = 0 ∨ v i = 1 from ht i hi) with h' | h' <;> simp [h']

#print axioms vertex_exposed
#print axioms geometric_lift
end Winter
