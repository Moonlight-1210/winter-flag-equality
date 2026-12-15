import WinterStarCompletion
import WinterFaces

/-! Positive unital interpolation is stricter than contractive interpolation.
The criterion below gives actual affine retractions of convex hulls. -/
noncomputable section
open scoped Classical
open AffineExtension Set
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F G : Finset L} {x : L}

/-- Images of the coordinate functions under a positive unital section. -/
def PositiveRows (A : Cloud L) (S G : Finset L) : Prop :=
  ∃ w : G → Func L, (∀ i, w i ∈ A.V) ∧
    (∀ i j : G, w i j = if i = j then 1 else 0) ∧
    (∀ i, ∀ z ∈ S, 0 ≤ w i z) ∧ ∀ z ∈ S, ∑ i, w i z = 1

namespace StarData
variable (D : StarData A S F)

theorem rows_necessary (hs : G ⊆ S) (hx : x ∈ S \ F) (hr : A.PositiveRows S G) :
    G.card ≤ (D.block x).card := by
  obtain ⟨w,hw,ew,hp,hu⟩ := hr
  have h (j : G) (_ : j ∈ Finset.univ) : (1:ℝ) ≤ ∑ i ∈ D.block x, w j i := by
    rw [D.same_sum hx (D.owner_top (hs j.property)) (hw j)]
    have hi : j.val ∈ D.block (D.owner j) := Finset.mem_filter.mpr ⟨hs j.property,rfl⟩
    have hnn (i) (hi : i ∈ D.block (D.owner j)) : 0 ≤ w j i :=
      hp _ _ (Finset.mem_filter.mp hi).1
    simpa only [ew j j,if_true] using Finset.single_le_sum hnn hi
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_comm,Finset.sum_congr rfl (fun i hi =>
    hu i (show i ∈ S from (Finset.mem_filter.mp (show i ∈ D.block x from hi)).1))] at hh
  simpa using hh

theorem rows_sufficient (he : A.Ex G S) (hp : G ⊂ S) (hx : x ∈ S \ F)
    (hc : G.card ≤ (D.block x).card) : A.PositiveRows S G := by
  obtain ⟨j,hj⟩ := he.2.1
  let a : ℝ := (D.block x).card - (G.card : ℝ)
  have ha : 0 ≤ a := sub_nonneg.mpr (by exact_mod_cast hc)
  let s := (∑ i ∈ G, entry G i) + a • entry G j
  have h1 : s 1 = (D.block x).card := by
    have et (i) (hi : i ∈ G) : entry G i 1 = 1 := entry_apply _ hi
    unfold s
    rw [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,et j hj,
      Finset.sum_congr rfl et,Finset.sum_const,nsmul_eq_mul,smul_eq_mul,mul_one,mul_one]
    exact add_sub_cancel _ _
  have hle (u : G → ℝ) (hu : ∀ i, 0 ≤ u i) (y : L) : D.prescribed G y u ≤ s u := by
    have hu' (i) (hi : i ∈ G) : 0 ≤ entry G i u := by rw [entry_apply u hi]; apply hu
    unfold s prescribed
    rw [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul]
    exact le_add_of_le_of_nonneg (Finset.sum_le_sum_of_subset_of_nonneg
      Finset.inter_subset_right (fun i hi _ => hu' i hi)) (mul_nonneg ha (hu' _ hj))
  obtain ⟨R,hr,er,em⟩ := D.complete he hp s
  have one (i) (hi : i ∈ S) : R 1 i = 1 := by
    by_cases hg : i ∈ G
    · exact er 1 ⟨i,hg⟩
    have hy := D.owner_top hi
    rw [em 1 _ hy _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hi,rfl⟩,hg⟩),
      D.prescribed_const 1 _ 1 (fun _ _ => rfl),mul_one,h1,D.same_card hx hy,← D.total G,
      add_sub_cancel_right,div_self (D.misses he hp hy).ne']
  let d (i k : G) : ℝ := if i = k then 1 else 0
  refine ⟨fun i => R (d i),fun _ => hr _,fun _ _ => er _ _,?_,?_⟩
  · intro k i hi
    change 0 ≤ R (d k) i
    by_cases hg : i ∈ G
    · rw [er (d k) ⟨i,hg⟩]
      unfold d
      split <;> norm_num
    have hy := D.owner_top hi
    rw [em _ _ hy _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hi,rfl⟩,hg⟩)]
    exact div_nonneg (sub_nonneg.mpr (hle _ (fun _ => by unfold d; split <;> norm_num) _))
      (D.misses he hp hy).le
  intro z hz
  have e : ∑ i, d i = 1 := by ext; simp [Finset.sum_apply,d]
  rw [← Finset.sum_apply,← map_sum,e,one _ hz]

theorem rows_iff (he : A.Ex G S) (hp : G ⊂ S) (hx : x ∈ S \ F) :
    A.PositiveRows S G ↔ G.card ≤ (D.block x).card :=
  ⟨D.rows_necessary he.1 hx,D.rows_sufficient he hp hx⟩

end StarData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P S F G : Finset E} {x : E}

theorem fixes_hull (r : E →ᵃ[ℝ] E) {K : Set E} (hr : ∀ z ∈ K, r z = z) :
    ∀ z ∈ convexHull ℝ K, r z = z := by
  have hc : Convex ℝ {z | r z = z} := by
    intro x hx y hy a b ha hb hab
    change r x = x at hx
    change r y = y at hy
    change r (a • x + b • y) = a • x + b • y
    have hv (z : E) : r z = r.linear z + r 0 := by
      simpa using (show r (z+0) = r.linear z + r 0 from r.map_vadd 0 z)
    have eq : r (a • x + b • y) = a • r x + b • r y := by
      rw [hv,hv x,hv y,map_add,map_smul,map_smul,smul_add,smul_add,
        add_add_add_comm (a • r.linear x) (a • r 0),← add_smul,hab,one_smul]
    rw [eq,hx,hy]
  exact fun _ hz => convexHull_min (t := {z | r z = z}) (fun _ h => hr _ h) hc hz

theorem PositiveRows.retract (h : (polytope P).PositiveRows S G) :
    ∃ r : E →ᵃ[ℝ] E, MapsTo r (convexHull ℝ (S : Set E)) (convexHull ℝ (G : Set E)) ∧
      ∀ z ∈ convexHull ℝ (G : Set E), r z = z := by
  obtain ⟨w,hw,ew,hp,hu⟩ := h
  change ∀ i, ∃ l : E →ₗ[ℝ] ℝ, ∃ c : ℝ, ∀ z, w i z = l z + c at hw
  choose l c e using hw
  let r : E →ᵃ[ℝ] E :=
    { toFun := fun z => ∑ i : G, w i z • i.val
      linear := ∑ i : G, (l i).smulRight i.val
      map_vadd' := by
        intro z v
        simp only [vadd_eq_add,LinearMap.sum_apply,LinearMap.smulRight_apply,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [e,e,map_add,add_assoc,add_smul] }
  refine ⟨r,?_,fixes_hull r ?_⟩
  · refine convexHull_min (t := r ⁻¹' convexHull ℝ (G : Set E))
      ?_ (Convex.affine_preimage r (convex_convexHull ℝ _))
    intro z hz
    exact (convex_convexHull ℝ (G : Set E)).sum_mem
      (w := fun i => w i z) (z := fun i => i.val)
      (fun i _ => hp i z hz) (hu z hz) (fun i _ => subset_convexHull ℝ _ i.property)
  intro z hz
  change ∑ i : G, w i z • i.val = z
  simp only [ew _ ⟨z,hz⟩,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem compose {u : E → ℝ} (hu : u ∈ affineSpace E) (r : E →ᵃ[ℝ] E) :
    u ∘ r ∈ affineSpace E := by
  obtain ⟨l,c,hl⟩ := hu
  refine ⟨l.comp r.linear,l (r 0) + c,?_⟩
  intro z
  have hz : r z = r.linear z + r 0 := by
    simpa using (show r (z+0) = r.linear z + r 0 from r.map_vadd 0 z)
  simp only [Function.comp_apply,hl,hz,map_add,LinearMap.comp_apply,add_assoc]

theorem StarData.retract_iff (D : (polytope P).StarData S F)
    (he : (polytope P).Ex G S) (hp : G ⊂ S) (hx : x ∈ S \ F) :
    (∃ r : E →ᵃ[ℝ] E, MapsTo r (convexHull ℝ (S : Set E)) (convexHull ℝ (G : Set E)) ∧
      ∀ z ∈ convexHull ℝ (G : Set E), r z = z) ↔ G.card ≤ (D.block x).card := by
  rw [← D.rows_iff he hp hx]
  refine ⟨?_,PositiveRows.retract⟩
  rintro ⟨r,hr,er⟩
  obtain ⟨R,hm,em,_⟩ := D.complete he hp 0
  let d (i k : G) : ℝ := if i = k then 1 else 0
  have hf (i : G) := er _ (subset_convexHull ℝ _ i.property)
  refine ⟨fun i => R (d i) ∘ r,fun i => compose (hm _) _,?_,?_,?_⟩
  · intro i j
    change R (d i) (r j) = _
    rw [hf j,em]
  · intro i z hz
    have h : Effect G (R (d i)) := by
      intro k hk
      rw [em _ ⟨k,hk⟩]
      unfold d
      split <;> norm_num
    exact ((effect_on_hull (hm _)).mp h _ (hr (subset_convexHull ℝ _ hz))).1
  intro z hz
  have e : ∑ i, d i = 1 := by ext; simp [Finset.sum_apply,d]
  have h := affine_agree_hull (T := G) (hm 1) (polytope P).unit
    (fun k hk => em 1 ⟨k,hk⟩) _ (hr (subset_convexHull ℝ _ hz))
  simp only [Function.comp_apply,← Finset.sum_apply,← map_sum,e]
  exact h

#print axioms StarData.rows_iff
#print axioms StarData.retract_iff
end Winter.Cloud
