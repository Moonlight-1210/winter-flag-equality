import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The two possible orientations of a join layer.
All hulls are real convex hulls. The range extension property quantifies over
actual supporting affine functions on these hulls. The obstruction arguments
use no abstract predicate for faces or for covering pairs of vertices.
-/
noncomputable section
open Set
namespace WinterSigns

variable {E J : Type*} [AddCommGroup E] [Module ℝ E]

/-- Generators after translating or reflecting the upper coordinates. -/
def generators (s : ℝ) (V S : Set E) : Set (ℝ × E) :=
  ({0} ×ˢ V) ∪ (fun x => ((1 : ℝ), s • x)) '' S

def body (s : ℝ) (V S : Set E) := convexHull ℝ (generators s V S)

section Positive
variable [TopologicalSpace E]

/-- Both endpoint layers of an actual positive hull have binary slacks.
Only the height-one slice of the half-space description is needed. -/
structure Positive (V S : Set E) (l : J → E →L[ℝ] ℝ) (b c : J → ℝ) : Prop where
  sub : S ⊆ V
  nonempty : S.Nonempty
  binary : ∀ j, ∀ x ∈ V, l j x + b j = 0 ∨ l j x + b j = 1
  topBinary : ∀ j, ∀ x ∈ S, l j x + b j + c j = 0 ∨ l j x + b j + c j = 1
  hull : ∀ x, ((1 : ℝ),x) ∈ body 1 V S ↔ ∀ j, 0 ≤ l j x + b j + c j

namespace Positive
variable {V S : Set E} {l : J → E →L[ℝ] ℝ} {b c : J → ℝ}
  (H : Positive V S l b c)

include H

theorem top {x : E} : ((1 : ℝ),x) ∈ body 1 V S ↔ x ∈ convexHull ℝ S := by
  have hv := H.nonempty.mono H.sub
  have he : generators 1 V S = ({(0 : ℝ)} ×ˢ V) ∪ ({(1 : ℝ)} ×ˢ S) := by
    ext ⟨t,y⟩
    simp [generators, eq_comm, and_comm]
  unfold body
  rw [he, convexHull_union ((singleton_nonempty _).prod hv)
    ((singleton_nonempty _).prod H.nonempty),
    convexHull_prod, convexHull_prod, convexHull_singleton, convexHull_singleton,
    mem_convexJoin]
  constructor
  · rintro ⟨⟨r,y⟩,⟨hr,hy⟩,⟨t,z⟩,⟨ht,hz⟩,a,d,_,_,had,heq⟩
    change r = 0 at hr
    change t = 1 at ht
    subst r t
    have hd := congrArg Prod.fst heq
    simp at hd
    have ha : a = 0 := by linarith
    have hzx := congrArg Prod.snd heq
    simp [hd,ha] at hzx
    exact hzx ▸ hz
  · intro hx
    exact ⟨(0,x),⟨rfl,convexHull_mono H.sub hx⟩,(1,x),⟨rfl,hx⟩,
      0,1,le_rfl,zero_le_one,zero_add _,by simp⟩

theorem decreasing {j : J} (hj : c j < 0) :
    c j = -1 ∧ ∀ x ∈ S, l j x + b j = 1 := by
  have ht (x : E) (hx : x ∈ S) : c j = -1 ∧ l j x + b j = 1 := by
    rcases H.binary j x (H.sub hx) with h | h <;>
      rcases H.topBinary j x hx with k | k <;> constructor <;> linarith
  obtain ⟨z,hz⟩ := H.nonempty
  exact ⟨(ht z hz).1,fun x hx => (ht x hx).2⟩

theorem upper (j : J) {x : E} (hx : x ∈ convexHull ℝ V) : l j x + b j ≤ 1 := by
  have hu : V ⊆ {y | l j y ≤ 1 - b j} := by
    intro y hy
    change l j y ≤ 1 - b j
    rcases H.binary j y hy with h | h <;> linarith
  exact (le_sub_iff_add_le.mp
    (convexHull_min hu (convex_halfSpace_le (l j).toLinearMap.isLinear _) hx))

theorem selected {x : E} :
    x ∈ convexHull ℝ S ↔ x ∈ convexHull ℝ V ∧ ∀ j, c j < 0 → l j x + b j = 1 := by
  have eq := H.top.symm.trans (H.hull x)
  constructor
  · intro hx
    have hx' := convexHull_mono H.sub hx
    refine ⟨hx',fun j hj => ?_⟩
    linarith [H.upper j hx', (H.decreasing hj).1, eq.mp hx j]
  rintro ⟨hx,hneg⟩
  apply eq.mpr
  intro j
  rcases lt_or_ge (c j) 0 with h | h
  · linarith [hneg j h, (H.decreasing h).1]
  have hl : V ⊆ {y | -b j ≤ l j y} := by
    intro y hy
    change -b j ≤ l j y
    rcases H.binary j y hy with k | k <;> linarith
  have hx' : -b j ≤ l j x :=
    convexHull_min hl (convex_halfSpace_ge (l j).toLinearMap.isLinear _) hx
  linarith

/-- The selected generators span an exposed face. Redundant inequalities and
the case in which the entire lower layer is selected are allowed. -/
theorem exposed [Fintype J] : IsExposed ℝ (convexHull ℝ V) (convexHull ℝ S) := by
  classical
  let face (j : J) := {x ∈ convexHull ℝ V | l j x + b j = 1}
  let family := insert (convexHull ℝ V)
    ((Finset.univ.filter fun j => c j < 0).image face)
  have he : convexHull ℝ S = ⋂₀ (family : Set (Set E)) := by
    ext x
    rw [H.selected, mem_sInter]
    constructor
    · rintro ⟨hx,h⟩ F hF
      change F ∈ family at hF
      rcases Finset.mem_insert.mp hF with rfl | hF
      · exact hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hF
      exact ⟨hx,h j (Finset.mem_filter.mp hj).2⟩
    · intro hx
      refine ⟨hx _ (Finset.mem_insert_self _ _),fun j hj => ?_⟩
      exact (show x ∈ face j from hx _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩))).2
  rw [he]
  apply IsExposed.sInter (Finset.insert_nonempty _ _)
  intro F hF
  rcases Finset.mem_insert.mp hF with rfl | hF
  · exact IsExposed.refl _
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hF
  rintro ⟨z,hz,hz'⟩
  refine ⟨l j,?_⟩
  ext x
  constructor
  · rintro ⟨hx,k⟩
    exact ⟨hx,fun y hy => by linarith [H.upper j hy]⟩
  · rintro ⟨hx,k⟩
    exact ⟨hx,by linarith [H.upper j hx,k z hz]⟩

end Positive
end Positive



/-- Range-preserving affine extension on nonempty supporting zero sets. -/
def Extends (P : Set E) : Prop :=
  ∀ h f : E →ᵃ[ℝ] ℝ, (∀ x ∈ P, 0 ≤ h x) → (∃ x ∈ P, h x = 0) →
    ∃ g : E →ᵃ[ℝ] ℝ, (∀ x ∈ P, h x = 0 → g x = f x) ∧
      ∀ x ∈ P, ∃ y ∈ P, h y = 0 ∧ g x = f y

private theorem decomp (f : E →ᵃ[ℝ] ℝ) (x : E) :
    f x = f.linear x + f 0 := by
  simpa [vadd_eq_add] using f.map_vadd (0 : E) x

private theorem mix (f : E →ᵃ[ℝ] ℝ) (x y : E) {a b : ℝ} (hab : a+b=1) :
    f (a • x + b • y) = a*f x + b*f y := by
  rw [decomp f _, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, decomp f x, decomp f y]
  linarith [congrArg (fun t => t * f 0) hab]

/-- Check strict inequalities on the generating points of a supporting zero
set. The proof also gives global nonnegativity on the convex hull. -/
private theorem on_hull {T : Set E} {h f : E →ᵃ[ℝ] ℝ} {a b : ℝ}
    (test : ∀ x ∈ T, 0 ≤ h x ∧ (h x = 0 → a < f x ∧ f x < b)) :
    ∀ x ∈ convexHull ℝ T, 0 ≤ h x ∧ (h x = 0 → a < f x ∧ f x < b) := by
  suffices hc : Convex ℝ {x | 0 ≤ h x ∧ (h x = 0 → a < f x ∧ f x < b)} from
    fun _ hx => convexHull_min (fun x hx => test x hx) hc hx
  rintro x ⟨hx,fx⟩ y ⟨hy,fy⟩ u v hu hv huv
  change 0 ≤ h _ ∧ (h _ = 0 → _)
  rw [mix h x y huv, mix f x y huv]
  refine ⟨add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy),fun he => ?_⟩
  rcases hu.eq_or_lt with h0 | hp
  · have hv1 : v = 1 := by linarith
    simpa [← h0,hv1] using fy (by simpa [← h0,hv1] using he)
  rcases hv.eq_or_lt with h0 | hq
  · have hu1 : u = 1 := by linarith
    simpa [← h0,hu1] using fx (by simpa [← h0,hu1] using he)
  have hx0 : h x = 0 := by
    by_contra hh
    linarith [mul_pos hp (lt_of_le_of_ne hx (Ne.symm hh)), mul_nonneg hv hy]
  have hy0 : h y = 0 := by
    by_contra hh
    linarith [mul_pos hq (lt_of_le_of_ne hy (Ne.symm hh)), mul_nonneg hu hx]
  have hlo := add_lt_add (mul_lt_mul_of_pos_left (fx hx0).1 hp)
    (mul_lt_mul_of_pos_left (fy hy0).1 hq)
  have hhi := add_lt_add (mul_lt_mul_of_pos_left (fx hx0).2 hp)
    (mul_lt_mul_of_pos_left (fy hy0).2 hq)
  rw [← add_mul,huv,one_mul] at hlo hhi
  exact ⟨hlo,hhi⟩

/-- Every affine function on the two layers has bottom values f and upper
values s f + c, where s accounts for the orientation. -/
def lift (s : ℝ) (f : E →ᵃ[ℝ] ℝ) (c : ℝ) : ℝ × E →ᵃ[ℝ] ℝ :=
  f.comp AffineMap.snd + (c + (s-1)*f 0) • AffineMap.fst

@[simp] theorem lift_low (s : ℝ) (f : E →ᵃ[ℝ] ℝ) (c : ℝ) (x : E) :
    lift s f c (0,x) = f x := by
  change f x + (c + (s-1)*f 0)*0 = _
  ring

@[simp] theorem lift_high (s : ℝ) (f : E →ᵃ[ℝ] ℝ) (c : ℝ) (x : E) :
    lift s f c (1,s • x) = s * f x + c := by
  change f (s • x) + (c + (s-1)*f 0)*1 = _
  rw [decomp f _, map_smul, smul_eq_mul, decomp f x]
  ring

theorem split_affine (s : ℝ) (g : ℝ × E →ᵃ[ℝ] ℝ) :
    ∃ (f : E →ᵃ[ℝ] ℝ) (c : ℝ),
      (∀ x, g (0,x) = f x) ∧ (∀ x, g (1,s • x) = s * f x + c) := by
  refine ⟨g.comp (LinearMap.inr ℝ ℝ E).toAffineMap, g (1,0) - s*g 0,
    fun _ => rfl, fun x => ?_⟩
  change g (1, s • x) = s * g (0,x) + _
  have he : ((1:ℝ),s • x) = (1,0) + s • ((0:ℝ),x) := by simp
  rw [he,decomp g _,map_add,map_smul,smul_eq_mul,decomp g (0,x),decomp g (1,0)]
  ring


/-- A scalar test for the supporting hyperplane to have codimension one.
All affine data are restricted to the two sets of actual generators. -/
def Rigid (s : ℝ) (V S : Set E) (h : E →ᵃ[ℝ] ℝ) (c : ℝ) : Prop :=
  ∀ (g : E →ᵃ[ℝ] ℝ) (d : ℝ), (∀ x ∈ V, h x = 0 → g x = 0) →
    (∀ x ∈ S, s*h x+c = 0 → s*g x+d = 0) →
    ∃ r : ℝ, (∀ x ∈ V, g x = r*h x) ∧ d = r*c

variable {V S : Set E} {s c t : ℝ} {h f : E →ᵃ[ℝ] ℝ}

/-- An affine objective strictly bracketing the zero face at two generators
prevents range-preserving extension from that very face. -/
theorem obstruction {a b : ℝ} (hs : S ⊆ V)
    (hr : Rigid s V S h c)
    (hn : ∃ x ∈ S, s*h x+c = 0)
    (hl : ∃ p ∈ generators s V S, lift s f t p = a)
    (hu : ∃ p ∈ generators s V S, lift s f t p = b)
    (lower : ∀ x ∈ V, 0 ≤ h x ∧ (h x = 0 → a < f x ∧ f x < b))
    (upper : ∀ x ∈ S, 0 ≤ s*h x+c ∧ (s*h x+c = 0 → a < s*f x+t ∧ s*f x+t < b)) :
    ¬ Extends (body s V S) := by
  let H := lift s h c
  let F := lift s f t
  have ht : ∀ p ∈ body s V S, 0 ≤ H p ∧ (H p = 0 → a < F p ∧ F p < b) := by
    apply on_hull
    rintro p (⟨hp,hx⟩ | ⟨x,hx,rfl⟩)
    · have h0 : p = (0,p.2) := Prod.ext hp rfl
      rw [h0]
      simpa only [H,F,lift_low] using lower p.2 hx
    · simpa only [H,F,lift_high] using upper x hx
  have hbot (x : E) (hx : x ∈ V) : ((0:ℝ),x) ∈ body s V S :=
    subset_convexHull ℝ _ (Or.inl ⟨rfl,hx⟩)
  have htop (x : E) (hx : x ∈ S) : ((1:ℝ),s • x) ∈ body s V S :=
    subset_convexHull ℝ _ (Or.inr ⟨x,hx,rfl⟩)
  obtain ⟨z,hz,hz'⟩ := hn
  intro hE
  obtain ⟨G,he,hg⟩ := hE H F (fun p hp => (ht p hp).1)
      ⟨_,htop z hz,by simpa only [H,lift_high] using hz'⟩
  obtain ⟨g,d,hg0,hg1⟩ := split_affine s (G-F)
  have hdiff (p : ℝ × E) (hp : p ∈ body s V S) (h0 : H p = 0) :
      (G-F) p = 0 := by
    change G p - F p = 0
    exact sub_eq_zero.mpr (he p hp h0)
  obtain ⟨r,hv,hd⟩ := hr g d
    (fun x hx h0 => (hg0 x).symm.trans
      (hdiff _ (hbot x hx) (by simpa only [H,lift_low] using h0)))
    (fun x hx h0 => (hg1 x).symm.trans
      (hdiff _ (htop x hx) (by simpa only [H,lift_high] using h0)))
  have hx (p : ℝ × E) (hp : p ∈ generators s V S) :
      a < F p + r*H p ∧ F p + r*H p < b := by
    obtain ⟨y,hy,hy0,hy'⟩ := hg p (subset_convexHull ℝ _ hp)
    have hval : (G-F) p = r*H p := by
      rcases hp with ⟨h0,hx⟩ | ⟨x,hx,rfl⟩
      · rw [show p = (0,p.2) from Prod.ext h0 rfl,hg0,hv _ hx]
        simp [H]
      rw [hg1,hv _ (hs hx),hd]
      simp only [H,lift_high]
      ring
    change G p - F p = _ at hval
    rw [show F p+r*H p = F y by linarith]
    exact (ht y hy).2 hy0
  obtain ⟨x,hx',hx0⟩ := hl
  obtain ⟨y,hy',hy1⟩ := hu
  change F x = a at hx0
  change F y = b at hy1
  rcases le_total 0 r with hr'|hr'
  · linarith [(hx y hy').2, mul_nonneg hr' (ht y (subset_convexHull ℝ _ hy')).1]
  · linarith [(hx x hx').1, mul_nonpos_of_nonpos_of_nonneg hr'
      (ht x (subset_convexHull ℝ _ hx')).1]

/-- A supporting hyperplane on the bottom has a unique equation up to a scalar. -/
def BottomFacet (V : Set E) (a : E →ᵃ[ℝ] ℝ) : Prop :=
  ∀ g : E →ᵃ[ℝ] ℝ, (∀ x ∈ V, a x = 0 → g x = 0) →
    ∃ r : ℝ, ∀ x ∈ V, g x = r*a x

/-- Positive orientation. The zero facet of a on the bottom and any selected
zero z suffice. The support of h is exactly the selected part and a separates
the two opposite levels of the chosen face. No product classification is used. -/
theorem positive_obstruction (hs : S ⊆ V)
    (a d h : E →ᵃ[ℝ] ℝ) (ha : BottomFacet V a)
    (hn : ∀ x ∈ V, 0 ≤ a x)
    (hh : ∀ x ∈ V, h x = 0 ∨ (h x = 1 ∧ x ∈ S))
    (ht : ∀ x ∈ S, h x = 1)
    (hd : ∀ x ∈ V, 0 ≤ d x ∧ d x ≤ 1)
    (mid : ∀ x ∈ S, a x = 0 → 0 < d x ∧ d x < 1)
    (hz : ∃ z ∈ S, a z = 0)
    (hx : ∃ x ∈ S, d x = 0)
    (hy : ∃ y ∈ S, d y = 1) :
    ¬ Extends (body 1 V S) := by
  obtain ⟨z,hz,hz'⟩ := hz
  obtain ⟨x,hx,hx'⟩ := hx
  obtain ⟨y,hy,hy'⟩ := hy
  have hr : Rigid 1 V S a 0 := by
    intro g c h0 h1
    obtain ⟨r,hg⟩ := ha g h0
    refine ⟨r,hg,?_⟩
    have k := h1 z hz (by simp [hz'])
    rw [hg z (hs hz),hz'] at k
    linarith
  let u := d - (2:ℝ) • h
  have hu (p : E) : u p = d p - 2*h p := rfl
  apply obstruction (a := -2) (b := 2) (t := 3) (f := u) hs hr
    ⟨z,hz,by simp [hz']⟩
  · exact ⟨(0,x),Or.inl ⟨rfl,hs hx⟩,by rw [lift_low,hu,hx',ht _ hx]; norm_num⟩
  · exact ⟨(1,(1:ℝ) • y),Or.inr ⟨y,hy,rfl⟩,by rw [lift_high,hu,hy',ht _ hy]; norm_num⟩
  · intro p hp
    refine ⟨hn p hp,fun hp0 => ?_⟩
    rw [hu]
    obtain ⟨dp,dp'⟩ := hd p hp
    rcases hh p hp with h0|h1
    · constructor <;> linarith
    · obtain ⟨e,e'⟩ := mid p h1.2 hp0
      constructor <;> linarith [h1.1]
  · intro p hp
    refine ⟨by linarith [hn p (hs hp)],fun hp0 => ?_⟩
    rw [hu,ht p hp]
    obtain ⟨e,e'⟩ := mid p hp (by linarith)
    constructor <;> linarith


/-- In the reflected orientation, two selected generators from the
respective blocks reduce a two-dimensional annihilator to one dimension. -/
theorem negative_rigid {A B O : Set E}
    (hv : V = A ∪ B ∪ O)
    (a b : E →ᵃ[ℝ] ℝ)
    (ha : BottomFacet A a) (hb : BottomFacet B b)
    (hA : ∀ x ∈ A, b x = 0) (hB : ∀ x ∈ B, a x = 0)
    (hO : ∀ x ∈ O, a x = 0 ∧ b x = 0)
    {p q : E} (hp : p ∈ S) (hpA : p ∈ A) (hp' : a p = 1)
    (hq : q ∈ S) (hqB : q ∈ B) (hq' : b q = 1) :
    Rigid (-1) V S (a+b) 1 := by
  intro g c h0 h1
  obtain ⟨r,hr⟩ := ha g (fun x hx hx0 =>
    h0 x (hv.symm ▸ Or.inl (Or.inl hx)) (by change a x+b x = 0; rw [hx0,hA x hx,add_zero]))
  obtain ⟨t,ht⟩ := hb g (fun x hx hx0 =>
    h0 x (hv.symm ▸ Or.inl (Or.inr hx)) (by change a x+b x = 0; rw [hx0,hB x hx,add_zero]))
  have hpr := h1 p hp (by change -1*(a p+b p)+1 = 0; rw [hp',hA p hpA]; ring)
  have hqt := h1 q hq (by change -1*(a q+b q)+1 = 0; rw [hq',hB q hqB]; ring)
  rw [hr p hpA,hp'] at hpr
  rw [ht q hqB,hq'] at hqt
  have hrt : r = t := by linarith
  refine ⟨r,?_,by linarith⟩
  intro x hx
  change g x = r*(a x+b x)
  have hu : x ∈ A ∪ B ∪ O := hv ▸ hx
  rcases hu with (hxa|hxb)|hxo
  · rw [hr _ hxa,hA _ hxa,add_zero]
  · rw [ht _ hxb,hB _ hxb,zero_add,hrt]
  · obtain ⟨h1,h2⟩ := hO _ hxo
    rw [h0 x hx (by change a x+b x = 0; rw [h1,h2,add_zero]),h1,h2]
    ring

theorem point_facet {z : E} {b : E →ᵃ[ℝ] ℝ} (hb : b z = 1) :
    BottomFacet {z} b := by
  intro g _
  refine ⟨g z,?_⟩
  rintro x (rfl : x = z)
  simp [hb]

/-- A missing vertex exposed by d and a selected vertex in the same
slack support contradict range extension in the reflected layer. -/
theorem negative_obstruction {A B O : Set E} (hs : S ⊆ V)
    (hfin : S.Finite) (hv : V = A ∪ B ∪ O)
    (a b d : E →ᵃ[ℝ] ℝ)
    (ha : BottomFacet A a) (hb : BottomFacet B b)
    (hA : ∀ x ∈ A, b x = 0) (hB : ∀ x ∈ B, a x = 0)
    (hO : ∀ x ∈ O, a x = 0 ∧ b x = 0)
    (hbin : ∀ x ∈ V, (a x = 0 ∨ a x = 1) ∧ (b x = 0 ∨ b x = 1))
    {p q x : E} (hp : p ∈ S) (hpA : p ∈ A) (hp' : a p = 1)
    (hq : q ∈ S) (hqB : q ∈ B) (hq' : b q = 1)
    (hx : x ∈ A) (hx' : a x = 1)
    (hd : ∀ y ∈ V, 0 ≤ d y ∧ d y ≤ 1)
    (hdx : d x = 1) (hdq : d q = 0) (hdS : ∀ y ∈ S, d y < 1) :
    ¬ Extends (body (-1) V S) := by
  have hr := negative_rigid hv a b ha hb hA hB hO hp hpA hp' hq hqB hq'
  obtain ⟨w,hw,hm⟩ := S.exists_max_image d hfin ⟨p,hp⟩
  have hw' := hdS w hw
  have ht (y : E) (hy : y ∈ V) : a y = 0 ∨ b y = 0 := by
    rw [hv] at hy
    rcases hy with (h|h)|h
    · exact Or.inr (hA y h)
    · exact Or.inl (hB y h)
    · exact Or.inl (hO y h).1
  let u := (2:ℝ) • a + d - (2:ℝ) • b
  have hu (y : E) : u y = 2*a y + d y - 2*b y := rfl
  have hab (y : E) : (a+b) y = a y+b y := rfl
  apply obstruction (a := -2) (b := 3) (t := (1+d w)/2) (f := u) hs hr
    ⟨q,hq,by rw [hab,hB _ hqB,hq']; ring⟩
  · exact ⟨(0,q),Or.inl ⟨rfl,hs hq⟩,by rw [lift_low,hu,hB _ hqB,hdq,hq']; ring⟩
  · exact ⟨(0,x),Or.inl ⟨rfl,hv.symm ▸ Or.inl (Or.inl hx)⟩,
      by rw [lift_low,hu,hx',hdx,hA _ hx]; ring⟩
  · intro y hy
    rw [hu,hab]
    obtain ⟨d0,d1⟩ := hd y hy
    obtain ⟨a0|a1,b0|b1⟩ := hbin y hy <;>
      refine ⟨by linarith,fun he => ?_⟩ <;> constructor <;> linarith
  · intro y hy
    rw [hu,hab]
    obtain ⟨d0,d1⟩ := hd y (hs hy)
    have dm := hm y hy
    have hsum : a y+b y ≤ 1 := by
      obtain ⟨a0|a1,b0|b1⟩ := hbin y (hs hy) <;>
        rcases ht y (hs hy) with h|h <;> linarith
    refine ⟨by linarith,fun he => ?_⟩
    rcases ht y (hs hy) with h|h <;> constructor <;> linarith


/-- Independent affine prescription on a block and its complement. -/
def Splits (A V : Set E) : Prop :=
  ∀ f g : E →ᵃ[ℝ] ℝ, ∃ u : E →ᵃ[ℝ] ℝ, (∀ x ∈ A, u x = f x) ∧
    (∀ x ∈ V, x ∉ A → u x = g x)

/-- A global test, before restricting to a smaller join. A second decreasing
inequality excludes x while h would still be one there. -/
theorem positive_pair {A : Set E} (hs : S ⊆ V)
    (hjoin : Splits A V)
    (h k : E →ᵃ[ℝ] ℝ)
    (hr : Rigid 1 V S h (-1))
    (hbin : ∀ x ∈ V, (h x = 0 ∨ h x = 1) ∧ (k x = 0 ∨ k x = 1))
    (ht : ∀ x ∈ S, h x = 1 ∧ k x = 1)
    {x z : E} (hx : x ∈ V) (hxA : x ∈ A) (hx' : h x = 1) (kx : k x = 0)
    (hz : z ∈ S) (hzA : z ∉ A) :
    ¬ Extends (body 1 V S) := by
  obtain ⟨u,hu,hu'⟩ := hjoin (h-k) ((-2:ℝ) • h)
  have hA (p : E) (hp : p ∈ A) : u p = h p - k p := hu p hp
  have hB (p : E) (hp : p ∈ V) (hp' : p ∉ A) : u p = -2*h p := hu' p hp hp'
  apply obstruction (a := -2) (b := 1) (t := 1/2) (f := u) hs hr
    ⟨z,hz,by rw [(ht z hz).1]; ring⟩
  · exact ⟨(0,z),Or.inl ⟨rfl,hs hz⟩,by rw [lift_low,hB z (hs hz) hzA,(ht z hz).1]; ring⟩
  · exact ⟨(0,x),Or.inl ⟨rfl,hx⟩,by rw [lift_low,hA _ hxA,hx',kx]; ring⟩
  · intro p hp
    obtain ⟨hh,hk⟩ := hbin p hp
    refine ⟨by rcases hh with e|e <;> linarith,fun hp0 => ?_⟩
    by_cases hpa : p ∈ A
    · rw [hA _ hpa,hp0]
      rcases hk with e|e <;> constructor <;> linarith
    · rw [hB _ hp hpa,hp0]
      constructor <;> linarith
  · intro p hp
    obtain ⟨hh,hk⟩ := ht p hp
    refine ⟨by linarith,fun _ => ?_⟩
    by_cases hpa : p ∈ A
    · rw [hA _ hpa]
      constructor <;> linarith
    · rw [hB _ (hs hp) hpa]
      constructor <;> linarith

namespace Positive
variable [TopologicalSpace E] {l : J → E →L[ℝ] ℝ} {b c' : J → ℝ}
    (H : Positive V S l b c')

def lower (l : J → E →L[ℝ] ℝ) (b : J → ℝ) (j : J) :=
  (l j).toLinearMap.toAffineMap + AffineMap.const ℝ E (b j)

include H

theorem indicator
    (hv : V ⊆ (convexHull ℝ V).extremePoints ℝ)
    (hjoin : ∀ x ∈ V, x ∉ S → ∃ A : Set E, x ∈ A ∧ (S \ A).Nonempty ∧ Splits A V)
    (he : Extends (body 1 V S))
    {j : J} (hj : c' j < 0)
    (hr : Rigid 1 V S (lower l b j) (c' j)) :
    ∀ x ∈ V, lower l b j x = 1 ↔ x ∈ S := by
  obtain ⟨hj',ht⟩ := H.decreasing hj
  rw [hj'] at hr
  intro x hx
  refine ⟨fun hx' => ?_,fun hs => ht x hs⟩
  by_contra hns
  obtain ⟨A,hxA,⟨z,hz,hzA⟩,hsplit⟩ := hjoin x hx hns
  have hnc : x ∉ convexHull ℝ S := fun h => hns (extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono H.sub) ⟨h,hv hx⟩))
  have hex : ∃ k, c' k < 0 ∧ l k x + b k ≠ 1 := by
    by_contra! hh
    exact hnc (H.selected.mpr ⟨subset_convexHull ℝ V hx,hh⟩)
  obtain ⟨k,hk,hkx⟩ := hex
  exact positive_pair H.sub hsplit _ (lower l b k) hr
    (fun y hy => ⟨H.binary _ y hy,H.binary _ y hy⟩)
    (fun y hy => ⟨ht _ hy,(H.decreasing hk).2 y hy⟩)
    hx hxA hx' ((H.binary k x hx).resolve_right hkx) hz hzA he
end Positive

#print axioms Positive.exposed
#print axioms obstruction
#print axioms positive_obstruction
#print axioms negative_obstruction
#print axioms Positive.indicator



private theorem hull_nonneg {T : Set E} {f : E →ᵃ[ℝ] ℝ}
    (h : ∀ x ∈ T, 0 ≤ f x) : ∀ x ∈ convexHull ℝ T, 0 ≤ f x := by
  have hsub : T ⊆ f ⁻¹' Ici 0 := h
  exact fun _ hx => convexHull_min hsub ((convex_Ici _).affine_preimage f) hx

/-- For a selected vertical pair outside A the coefficient of height is
pinned. Extension from the resulting exposed face makes a binary partition
of A into a join. The bound M merely rescales an arbitrary objective. -/
theorem split_selected {A : Set E} (hA : A ⊆ V) (hs : S ⊆ V)
    (hfin : A.Finite) (hne : A.Nonempty) (hz : (S \ A).Nonempty)
    (hjoin : Splits A V) (he : Extends (body 1 V S))
    (h : E →ᵃ[ℝ] ℝ)
    (h1 : ∀ x ∈ A, x ∈ S → h x = 1)
    (h0 : ∀ x ∈ A, x ∉ S → h x = 0) :
    Splits (A ∩ S) A := by
  obtain ⟨z,hz,hzA⟩ := hz
  intro f g
  obtain ⟨w,_,hm⟩ := A.exists_max_image (fun x => |g x - f x|) hfin hne
  let M := |g w - f w|
  have hM : 0 ≤ M := abs_nonneg _
  obtain ⟨a,ha,ha'⟩ := hjoin h 0
  obtain ⟨b,hb,hb'⟩ := hjoin (g-f+AffineMap.const ℝ E M) 0
  have ha0 (x : E) (hx : x ∈ V) (hxa : x ∉ A) : a x = 0 := ha' _ hx hxa
  have hb0 (x : E) (hx : x ∈ V) (hxa : x ∉ A) : b x = 0 := hb' _ hx hxa
  have hb1 (x : E) (hx : x ∈ A) : b x = g x - f x + M := hb _ hx
  have hn (x : E) (hx : x ∈ V) : 0 ≤ a x ∧ 0 ≤ b x ∧ b x ≤ 2*M := by
    by_cases hxa : x ∈ A
    · obtain ⟨hlo,hhi⟩ := abs_le.mp (show |g x - f x| ≤ M from hm x hxa)
      rw [ha x hxa,hb1 x hxa]
      by_cases hxs : x ∈ S
      · rw [h1 x hxa hxs]
        exact ⟨zero_le_one,by linarith,by linarith⟩
      · rw [h0 x hxa hxs]
        exact ⟨le_rfl,by linarith,by linarith⟩
    rw [ha0 _ hx hxa,hb0 _ hx hxa]
    exact ⟨le_rfl,le_rfl,by linarith⟩
  let H := lift 1 a 0
  let G := lift 1 b (2*M)
  have ht : ∀ p ∈ generators 1 V S, 0 ≤ H p ∧ 0 ≤ G p ∧ G p ≤ 2*M + 2*M*H p := by
    rintro p (⟨hp,hx⟩|⟨x,hx,rfl⟩)
    · obtain ⟨ha,hb,hb'⟩ := hn _ hx
      rw [show p = (0,p.2) from Prod.ext hp rfl]
      simp only [H,G,lift_low]
      exact ⟨ha,hb,by linarith [mul_nonneg hM ha]⟩
    · obtain ⟨hax,hbx,hbx'⟩ := hn _ (hs hx)
      simp only [H,G,lift_high,one_mul,add_zero]
      refine ⟨hax,add_nonneg hbx (by linarith),?_⟩
      by_cases hxa : x ∈ A
      · rw [ha x hxa,h1 x hxa hx]
        linarith
      rw [ha0 _ (hs hx) hxa,hb0 _ (hs hx) hxa]
      linarith
  have hbot (x : E) (hx : x ∈ V) : ((0:ℝ),x) ∈ body 1 V S :=
    subset_convexHull ℝ _ (Or.inl ⟨rfl,hx⟩)
  have htop (x : E) (hx : x ∈ S) : ((1:ℝ),x) ∈ body 1 V S :=
    subset_convexHull ℝ _ (Or.inr ⟨x,hx,by simp⟩)
  have HH (x : E) : H (1,x) = a x := by
    have hx := lift_high 1 a 0 x
    simpa [H] using hx
  have GG (x : E) : G (1,x) = b x + 2*M := by
    have hx := lift_high 1 b (2*M) x
    simpa [G] using hx
  have az := ha0 z (hs hz) hzA
  obtain ⟨U,hU,hU'⟩ := he H G
    (hull_nonneg (fun _ hp => (ht _ hp).1))
    ⟨(1,z),htop z hz,by rw [HH,az]⟩
  have bound (p : ℝ × E) (hp : p ∈ body 1 V S) : 0 ≤ U p ∧ U p ≤ 2*M := by
    obtain ⟨q,hq,hq0,hval⟩ := hU' p hp
    rw [hval]
    refine ⟨hull_nonneg (f := G) (fun _ hx => (ht _ hx).2.1) q hq,?_⟩
    let Q := AffineMap.const ℝ (ℝ × E) (2*M) + (2*M) • H - G
    have hQ : ∀ x ∈ generators 1 V S, 0 ≤ Q x := fun x hx =>
      sub_nonneg.mpr (ht x hx).2.2
    have hQ' := hull_nonneg hQ q hq
    change 0 ≤ 2*M+2*M*H q-G q at hQ'
    rw [hq0] at hQ'
    linarith
  obtain ⟨u,c,hu0,hu1⟩ := split_affine 1 U
  simp only [one_smul,one_mul] at hu1
  have hu (x : E) (hx : x ∈ V) (ha : a x = 0) : u x = b x := by
    rw [← hu0,hU _ (hbot _ hx) (by simpa [H] using ha)]
    exact lift_low _ _ _ _
  have hc : c = 2*M := by
    have ht := hU _ (htop _ hz) (by rw [HH,az])
    rw [hu1,GG,hu z (hs hz) az] at ht
    linarith
  have hv (x : E) (hx : x ∈ S) : u x = 0 := by
    have h0 := (bound _ (hbot _ (hs hx))).1
    have h1 := (bound _ (htop _ hx)).2
    rw [hu0] at h0
    rw [hu1,hc] at h1
    linarith
  refine ⟨f+u+M • h-AffineMap.const ℝ E M,?_,?_⟩
  · rintro x ⟨hx,hxs⟩
    change f x + u x + M*h x - M = _
    rw [hv _ hxs,h1 x hx hxs]
    ring
  · intro x hx hxs
    have hn : x ∉ S := fun q => hxs ⟨hx,q⟩
    change f x + u x + M*h x - M = _
    rw [hu _ (hA hx) ((ha _ hx).trans (h0 _ hx hn)),hb1 _ hx,h0 _ hx hn]
    ring



/-- The positive orientation is a full prism. For each putatively missing
vertex only its own join block is used, along with a selected vertex outside
the block. Indecomposability need only be tested at the selected partition. -/
theorem Positive.full [TopologicalSpace E] {l : J → E →L[ℝ] ℝ} {b c : J → ℝ}
    (H : Positive V S l b c) (hfin : V.Finite)
    (hv : V ⊆ (convexHull ℝ V).extremePoints ℝ)
    (hjoin : ∀ x ∈ V, x ∉ S → ∃ A : Set E, A ⊆ V ∧ x ∈ A ∧
      (S \ A).Nonempty ∧ Splits A V ∧ ¬ Splits (A ∩ S) A)
    (hr : ∀ j, c j < 0 → Rigid 1 V S (Positive.lower l b j) (c j))
    (he : Extends (body 1 V S)) : S = V := by
  apply Subset.antisymm H.sub
  intro x hx
  by_contra hxs
  obtain ⟨A,hA,hxA,hz,hav,hn⟩ := hjoin x hx hxs
  have hnc : x ∉ convexHull ℝ S := fun h => hxs (extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono H.sub) ⟨h,hv hx⟩))
  have hex : ∃ j, c j < 0 := by
    by_contra! h
    exact hnc (H.selected.mpr ⟨subset_convexHull ℝ V hx,fun j hj =>
      False.elim ((h j).not_gt hj)⟩)
  obtain ⟨j,hj⟩ := hex
  have hi := H.indicator hv (fun y hy hys => by
    obtain ⟨B,_,hyB,hz',hb,_⟩ := hjoin y hy hys
    exact ⟨B,hyB,hz',hb⟩) he hj (hr j hj)
  apply hn
  apply split_selected hA H.sub (hfin.subset hA) ⟨x,hxA⟩ hz hav he (Positive.lower l b j)
  · exact fun y hy => (hi _ (hA hy)).mpr
  · intro y hy hys
    exact (H.binary j _ (hA hy)).resolve_right (fun h => hys ((hi _ (hA hy)).mp h))

#print axioms split_selected
#print axioms Positive.full
end WinterSigns

