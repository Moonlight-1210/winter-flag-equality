import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Graph-theoretic and convex-hull steps for the anti-blocking classification.
All graphs are simple. Vertex sets are finite subsets of an arbitrary type.
-/
noncomputable section
open scoped Pointwise Classical
namespace MakaiGraph

structure Graph (V : Type*) where
  E : V → V → Prop
  sym : ∀ {i j}, E i j → E j i
  loop : ∀ i, ¬ E i i

namespace Graph
variable {V : Type*} (G : Graph V)

/-- A path of length three must have a short chord. This excludes
induced P4 and C4. Walks with repeated vertices are excluded explicitly. -/
def Good (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
  G.E a b → G.E b c → G.E c d →
  a = c ∨ b = d ∨ G.E a c ∨ G.E b d

def Dominates (v : V) (S : Finset V) : Prop :=
  ∀ u ∈ S, u ≠ v → G.E v u

def Split (U W : Finset V) : Prop :=
  Disjoint U W ∧ ∀ u ∈ U, ∀ w ∈ W, ¬ G.E u w

def N (S : Finset V) (v : V) := S.filter fun u => u = v ∨ G.E v u

theorem good_subset {S T : Finset V} (h : G.Good S) (hT : T ⊆ S) : G.Good T :=
  fun a ha b hb c hc d hd => h a (hT ha) b (hT hb) c (hT hc) d (hT hd)

theorem nesting {S : Finset V} (h : G.Good S) {u v : V} (hu : u ∈ S)
    (hv : v ∈ S) (huv : G.E u v) : G.N S u ⊆ G.N S v ∨ G.N S v ⊆ G.N S u := by
  by_contra! hbad
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hbad.1
  obtain ⟨y,hy⟩ := Finset.sdiff_nonempty.mpr hbad.2
  obtain ⟨hxu,hxv⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyv,hyu⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨hxS,hx'⟩ := Finset.mem_filter.mp hxu
  obtain ⟨hyS,hy'⟩ := Finset.mem_filter.mp hyv
  have hnx : ¬ (x = v ∨ G.E v x) := fun hh => hxv (Finset.mem_filter.mpr ⟨hxS,hh⟩)
  have hny : ¬ (y = u ∨ G.E u y) := fun hh => hyu (Finset.mem_filter.mpr ⟨hyS,hh⟩)
  rcases hx' with rfl | hx'
  · exact hnx (.inr (G.sym huv))
  rcases hy' with rfl | hy'
  · exact hny (.inr huv)
  rcases h x hxS u hu v hv y hyS (G.sym hx') huv hy' with he | he | he | he
  · exact hnx (.inl he)
  · exact hny (.inl he.symm)
  · exact hnx (.inr (G.sym he))
  · exact hny (.inr he)

/-- A nonempty obstruction-free graph either has a universal vertex or
splits as two smaller induced subgraphs with no cross-edges. -/
theorem decompose {S : Finset V} (h : G.Good S) (hne : S.Nonempty) :
    (∃ v ∈ S, G.Dominates v S) ∨
    (∃ U W : Finset V, U ⊂ S ∧ W ⊂ S ∧ U ∪ W = S ∧ G.Split U W) := by
  obtain ⟨v,hv,hm⟩ := S.exists_max_image (fun x => (G.N S x).card) hne
  let U := G.N S v
  have hu : U ⊆ S := Finset.filter_subset _ _
  have hvu : v ∈ U := Finset.mem_filter.mpr ⟨hv,.inl rfl⟩
  by_cases hs : S ⊆ U
  · left
    exact ⟨v,hv,fun u hu' hne' => (Finset.mem_filter.mp (hs hu')).2.resolve_left hne'⟩
  right
  refine ⟨U,S \ U,⟨hu,hs⟩,Finset.sdiff_ssubset hu ⟨v,hvu⟩,
    Finset.union_sdiff_of_subset hu,Finset.disjoint_sdiff,?_⟩
  intro u hu' w hw huw
  obtain ⟨hwS,hwn⟩ := Finset.mem_sdiff.mp hw
  apply hwn
  rcases (Finset.mem_filter.mp hu').2 with huv | hvu'
  · exact Finset.mem_filter.mpr ⟨hwS,.inr (huv ▸ huw)⟩
  have hsub : G.N S u ⊆ G.N S v := by
    rcases G.nesting h (hu hu') hv (G.sym hvu') with hsub | hsub
    · exact hsub
    · exact (Finset.eq_of_subset_of_card_le hsub (hm u (hu hu'))).symm.subset
  exact hsub (Finset.mem_filter.mpr ⟨hwS,.inr huw⟩)

def comp : Graph V where
  E i j := i ≠ j ∧ ¬ G.E i j
  sym := fun h => ⟨Ne.symm h.1,fun h' => h.2 (G.sym h')⟩
  loop := fun _ h => h.1 rfl

/-- If both a graph and its complement avoid P4 and C4, every nonempty
induced subgraph has an isolated or a universal vertex. -/
theorem threshold {S : Finset V} (h : G.Good S) (hc : G.comp.Good S)
    (T : Finset V) (ht : T ⊆ S) (hne : T.Nonempty) :
    ∃ v ∈ T, G.Dominates v T ∨ G.comp.Dominates v T := by
  rcases G.decompose (G.good_subset h ht) hne with ⟨v,hv,hd⟩ | ⟨U,W,hu,hw,huw,hsep⟩
  · exact ⟨v,hv,.inl hd⟩
  rcases G.comp.decompose (G.comp.good_subset hc ht) hne with
    ⟨v,hv,hd⟩ | ⟨A,B,ha,hb,hab,hsep'⟩
  · exact ⟨v,hv,.inr hd⟩
  have hUn : U.Nonempty := by
    obtain ⟨x,hx,hx'⟩ := (Finset.ssubset_iff_of_subset hw.1).mp hw
    exact ⟨x,(Finset.mem_union.mp (huw.symm ▸ hx : x ∈ U ∪ W)).resolve_right hx'⟩
  have hWn : W.Nonempty := by
    obtain ⟨x,hx,hx'⟩ := (Finset.ssubset_iff_of_subset hu.1).mp hu
    exact ⟨x,(Finset.mem_union.mp (huw.symm ▸ hx : x ∈ U ∪ W)).resolve_left hx'⟩
  have hcross : ∀ u ∈ U, ∀ w ∈ W, G.comp.E u w := by
    intro u hu' w hw'
    exact ⟨fun he => Finset.disjoint_left.mp hsep.1 hu' (he.symm ▸ hw'),hsep.2 u hu' w hw'⟩
  have hiff : ∀ u ∈ U, ∀ w ∈ W, u ∈ A ↔ w ∈ A := by
    intro u hu' w hw'
    constructor
    · intro huA
      rcases Finset.mem_union.mp (hab.symm ▸ hw.1 hw' : w ∈ A ∪ B) with h | h
      · exact h
      · exact False.elim (hsep'.2 u huA w h (hcross u hu' w hw'))
    · intro hwA
      rcases Finset.mem_union.mp (hab.symm ▸ hu.1 hu' : u ∈ A ∪ B) with h | h
      · exact h
      · exact False.elim (hsep'.2 w hwA u h (G.comp.sym (hcross u hu' w hw')))
  obtain ⟨u,hu'⟩ := hUn
  obtain ⟨w,hw'⟩ := hWn
  have hall (x : V) (hx : x ∈ T) : x ∈ A ↔ w ∈ A := by
    rcases Finset.mem_union.mp (huw.symm ▸ hx : x ∈ U ∪ W) with hx' | hx'
    · exact hiff x hx' w hw'
    · exact (hiff u hu' x hx').symm.trans (hiff u hu' w hw')
  obtain ⟨x,hx,hx'⟩ := (Finset.ssubset_iff_of_subset hb.1).mp hb
  have hwA := (hall x hx).mp ((Finset.mem_union.mp (hab.symm ▸ hx : x ∈ A ∪ B)).resolve_right hx')
  exact False.elim (ha.2 (fun y hy => (hall y hy).mpr hwA))


def Clique (C : Finset V) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.E i j

def vertices (S : Finset V) : Set (V → ℝ) :=
  {x | (∀ i, i ∉ S → x i = 0) ∧ (∀ i, x i = 0 ∨ x i = 1) ∧
    ∀ i j, G.E i j → x i = 0 ∨ x j = 0}

def stable (S : Finset V) : Set (V → ℝ) := convexHull ℝ (G.vertices S)

def poly (S : Finset V) : Set (V → ℝ) :=
  {x | (∀ i, i ∉ S → x i = 0) ∧ (∀ i, 0 ≤ x i) ∧
    ∀ C ⊆ S, G.Clique C → ∑ i ∈ C, x i ≤ 1}

theorem stable_le_poly (S : Finset V) : G.stable S ⊆ G.poly S := by
  apply convexHull_min
  · rintro x ⟨hs,hb,he⟩
    refine ⟨hs, ?_, ?_⟩
    · intro i
      rcases hb i with hi | hi <;> linarith
    intro C _ hC
    by_cases hv : ∃ v ∈ C, x v = 1
    · obtain ⟨v,hv,hxv⟩ := hv
      rw [Finset.sum_eq_single_of_mem v hv, hxv]
      intro u hu hne
      exact (he u v (hC u hu v hv hne)).resolve_right (by linarith)
    · push Not at hv
      rw [Finset.sum_eq_zero (fun i hi => (hb i).resolve_right (hv i hi))]
      exact zero_le_one
  · rintro x ⟨hx,hx',hx''⟩ y ⟨hy,hy',hy''⟩ a b ha hb hab
    refine ⟨?_,?_,?_⟩
    · intro i hi
      simp [hx i hi,hy i hi]
    · intro i
      exact add_nonneg (mul_nonneg ha (hx' i)) (mul_nonneg hb (hy' i))
    intro C hC hc
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left (hx'' C hC hc) ha,
      mul_le_mul_of_nonneg_left (hy'' C hC hc) hb]

theorem stable_mono {S T : Finset V} (h : T ⊆ S) : G.stable T ⊆ G.stable S := by
  apply convexHull_mono
  rintro x ⟨hx,hb,he⟩
  exact ⟨fun i hi => hx i (fun hh => hi (h hh)),hb,he⟩

def restrictTo (T : Finset V) (x : V → ℝ) (i : V) := if i ∈ T then x i else 0

theorem poly_restrict {S T : Finset V} {x : V → ℝ} (hx : x ∈ G.poly S)
    (ht : T ⊆ S) : restrictTo T x ∈ G.poly T := by
  refine ⟨fun i hi => if_neg hi,?_,?_⟩
  · intro i
    unfold restrictTo
    split
    · exact hx.2.1 i
    · exact le_rfl
  intro C hC hc
  unfold restrictTo
  rw [Finset.sum_ite_of_true (fun _ hi => hC hi)]
  exact hx.2.2 C (hC.trans ht) hc

theorem stable_split {U W : Finset V} (hs : G.Split U W) :
    G.stable U + G.stable W ⊆ G.stable (U ∪ W) := by
  unfold stable
  rw [← convexHull_add]
  apply convexHull_mono
  intro z hz
  obtain ⟨x,⟨hx,hxb,hxe⟩,y,⟨hy,hyb,hye⟩,rfl⟩ := Set.mem_add.mp hz
  refine ⟨?_,?_,?_⟩
  · intro i hi
    simp only [Finset.mem_union,not_or] at hi
    simp [hx i hi.1, hy i hi.2]
  · intro i
    by_cases hi : i ∈ U
    · simpa [hy i (Finset.disjoint_left.mp hs.1 hi)] using hxb i
    · simpa [hx i hi] using hyb i
  intro i j hij
  simp only [Pi.add_apply]
  by_cases hi : i ∈ U
  · have hi' := hy i (Finset.disjoint_left.mp hs.1 hi)
    have hj' := hy j (fun h => hs.2 i hi j h hij)
    simpa [hi',hj'] using hxe i j hij
  by_cases hj : j ∈ U
  · have hi' := hy i (fun h => hs.2 j hj i h (G.sym hij))
    have hj' := hy j (Finset.disjoint_left.mp hs.1 hj)
    simpa [hi',hj'] using hxe i j hij
  simpa [hx i hi,hx j hj] using hye i j hij

def oneAt (v : V) (i : V) : ℝ := if i = v then 1 else 0

theorem unit_mem {S : Finset V} {v : V} (hv : v ∈ S) : oneAt v ∈ G.stable S := by
  apply subset_convexHull
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact if_neg (fun he : i = v => hi (he.symm ▸ hv))
  · intro i
    by_cases hi : i = v <;> simp [oneAt,hi]
  intro i j hij
  by_cases hi : i = v
  · subst i
    exact .inr (if_neg (fun he : j = v => G.loop v (he ▸ hij)))
  exact .inl (if_neg hi)

theorem poly_universal {S : Finset V} {v : V} (hv : v ∈ S)
    (hd : G.Dominates v S) (hsmall : G.poly (S.erase v) ⊆ G.stable (S.erase v)) :
    G.poly S ⊆ G.stable S := by
  intro x hx
  have hone : x v ≤ 1 := by
    have h := hx.2.2 {v} (Finset.singleton_subset_iff.mpr hv)
      (by intro i hi j hj hne; simp only [Finset.mem_singleton] at hi hj
          exact False.elim (hne (hi.trans hj.symm)))
    simpa using h
  have hcl (C : Finset V) (hC : C ⊆ S.erase v) (hc : G.Clique C) :
      ∑ i ∈ C, x i ≤ 1 - x v := by
    have hv' : v ∉ C := fun hh => (Finset.mem_erase.mp (hC hh)).1 rfl
    have hh : G.Clique (insert v C) := by
      intro i hi j hj hne
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hd j ((Finset.insert_subset_iff.mpr ⟨hv,hC.trans (Finset.erase_subset _ _)⟩) hj)
          (Ne.symm hne)
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact G.sym (hd i (Finset.mem_erase.mp (hC hi')).2 hne)
      exact hc i hi' j hj' hne
    have h := hx.2.2 (insert v C)
      (Finset.insert_subset_iff.mpr ⟨hv,hC.trans (Finset.erase_subset _ _)⟩) hh
    rw [Finset.sum_insert hv'] at h
    linarith
  rcases hone.eq_or_lt with he | hlt
  · have hxe : x = oneAt v := by
      funext i
      by_cases hi : i = v
      · simp [oneAt,hi,he]
      by_cases his : i ∈ S
      · have h := hcl {i} (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hi,his⟩))
          (by intro j hj k hk hne; simp only [Finset.mem_singleton] at hj hk
              exact False.elim (hne (hj.trans hk.symm)))
        simp only [Finset.sum_singleton] at h
        simp only [oneAt, if_neg hi]
        linarith [hx.2.1 i]
      simp [hx.1 i his,oneAt,hi]
    exact hxe.symm ▸ G.unit_mem hv
  let y := fun i => if i = v then 0 else (1-x v)⁻¹ * x i
  have hpos : 0 < 1-x v := sub_pos.mpr hlt
  have hy : y ∈ G.poly (S.erase v) := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      by_cases he : i = v
      · simp [y,he]
      have hs : i ∉ S := fun h => hi (Finset.mem_erase.mpr ⟨he,h⟩)
      simp [y,he,hx.1 i hs]
    · intro i
      unfold y
      split
      · exact le_rfl
      · exact mul_nonneg (inv_nonneg.mpr hpos.le) (hx.2.1 i)
    intro C hC hc
    have hsum : ∑ i ∈ C, y i = (1-x v)⁻¹ * ∑ i ∈ C, x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i hi => if_neg (Finset.mem_erase.mp (hC hi)).1)
    rw [hsum,inv_mul_le_iff₀ hpos]
    linarith [hcl C hC hc]
  have hys := G.stable_mono (Finset.erase_subset _ _) (hsmall hy)
  have hcomb := (convex_convexHull ℝ (G.vertices S)) (G.unit_mem hv) hys
    (hx.2.1 v) hpos.le (show x v + (1-x v) = 1 by ring)
  have he : x v • oneAt v + (1 - x v) • y = x := by
    funext i
    by_cases hi : i = v
    · simp [oneAt,y,hi]
    simp [oneAt,y,hi,← mul_assoc, mul_inv_cancel₀ hpos.ne']
  rw [he] at hcomb
  exact hcomb

/-- Clique inequalities suffice for the convex hull of stable-set
indicators on every induced P4,C4-free graph. -/
theorem stable_eq_poly (S : Finset V) (h : G.Good S) : G.stable S = G.poly S := by
  refine Set.Subset.antisymm (G.stable_le_poly S) ?_
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · intro x hx
      apply subset_convexHull
      have hh (i : V) : x i = 0 := hx.1 i (by simp [hS])
      exact ⟨hx.1,fun i => .inl (hh i),fun i _ _ => .inl (hh i)⟩
    rcases G.decompose h hS with ⟨v,hv,hd⟩ | ⟨U,W,hu,hw,he,hs⟩
    · exact G.poly_universal hv hd (ih _ (Finset.erase_ssubset hv)
        (G.good_subset h (Finset.erase_subset _ _)))
    intro x hx
    have xU := ih _ hu (G.good_subset h hu.1) (G.poly_restrict hx hu.1)
    have xW := ih _ hw (G.good_subset h hw.1) (G.poly_restrict hx hw.1)
    have hx' := G.stable_split hs (Set.add_mem_add xU xW)
    have hsum : restrictTo U x + restrictTo W x = x := by
      funext i
      by_cases hi : i ∈ U
      · simp [restrictTo,hi,Finset.disjoint_left.mp hs.1 hi]
      by_cases hj : i ∈ W
      · simp [restrictTo,hi,hj]
      have hnot : i ∉ S := by rw [← he]; simp [hi,hj]
      simp [restrictTo,hi,hj,hx.1 i hnot]
    rw [hsum,he] at hx'
    exact hx'

/-- Reconstruction from proper coordinate faces. The omitted edge and
the present edge rule out respectively the simplex and cube cases. -/
theorem reconstruct {S : Finset V} {P : Set (V → ℝ)} (hG : G.Good S)
    (hP : Convex ℝ P) (hpos : ∀ x ∈ P, ∀ i, 0 ≤ x i)
    (hsupp : ∀ x ∈ P, ∀ i, i ∉ S → x i = 0)
    (hproj : ∀ T ⊂ S, ∀ x ∈ P, restrictTo T x ∈ G.stable T)
    (hinc : ∀ T ⊂ S, G.stable T ⊆ P)
    (he : ∃ i ∈ S, ∃ j ∈ S, G.E i j)
    (hne : ¬ G.Clique S) : P = G.stable S := by
  apply Set.Subset.antisymm
  · rw [G.stable_eq_poly S hG]
    intro x hx
    refine ⟨hsupp x hx,hpos x hx,?_⟩
    intro C hc hcl
    have hcs : C ⊂ S := ⟨hc, fun hh => hne ((Finset.Subset.antisymm hc hh) ▸ hcl)⟩
    have hh := (G.stable_le_poly C (hproj C hcs x hx)).2.2 C (Finset.Subset.refl C) hcl
    unfold restrictTo at hh
    rwa [Finset.sum_ite_of_true (fun _ hi => hi)] at hh
  apply convexHull_min _ hP
  rintro x ⟨hs,hb,hi⟩
  obtain ⟨i,hiS,j,hjS,hij⟩ := he
  have hz : ∃ k ∈ S, x k = 0 := by
    rcases hi i j hij with h | h
    · exact ⟨i,hiS,h⟩
    · exact ⟨j,hjS,h⟩
  obtain ⟨k,hk,hxk⟩ := hz
  apply hinc _ (Finset.erase_ssubset hk)
  apply subset_convexHull
  refine ⟨?_,hb,hi⟩
  intro v hv
  by_cases hkv : v = k
  · exact hkv.symm ▸ hxk
  exact hs v (fun h => hv (Finset.mem_erase.mpr ⟨hkv,h⟩))


/-- Four-coordinate shadow of the extremal-pair condition. On coordinates
a,b,c,d, the inequality x_b + x_c ≤ 1 is known. The four specified points
certify that equality cuts out a facet of that coordinate face. For any
linear objective supported there, some point of the facet must attain a
value at least as high as e_a or at most as low as e_d. -/
def FourTest (S : Finset V) (P : Set (V → ℝ)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → b ≠ c → c ≠ d → a ≠ c → b ≠ d → a ≠ d →
    (∀ x ∈ P, x b + x c ≤ 1) →
    oneAt b ∈ P → oneAt c ∈ P → oneAt a ∈ P → oneAt d ∈ P →
    oneAt a + oneAt c ∈ P → oneAt b + oneAt d ∈ P →
    ∀ r s t u : ℝ, ∃ x ∈ P, x b + x c = 1 ∧
      (r*x a + s*x b + t*x c + u*x d ≤ u ∨
        r ≤ r*x a + s*x b + t*x c + u*x d)

/-- The same separating functional with values -1 and 1 on endpoint
vectors is enough for both P4 and C4. -/
theorem good_of_four {S : Finset V} {P : Set (V → ℝ)}
    (units : ∀ i ∈ S, oneAt i ∈ P)
    (corners : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ G.E i j → oneAt i + oneAt j ∈ P)
    (edges : ∀ i ∈ S, ∀ j ∈ S, G.E i j → ∀ x ∈ P, x i + x j ≤ 1)
    (hn : ∀ x ∈ P, ∀ i, 0 ≤ x i) (ht : FourTest S P) : G.Good S := by
  intro a ha b hb c hc d hd hab hbc hcd
  by_contra! hn'
  obtain ⟨hac,hbd,hnac,hnbd⟩ := hn'
  have hne : ∀ i j, G.E i j → i ≠ j := fun i _ h he => G.loop i (he.symm ▸ h)
  have had : a ≠ d := fun he => hnac (he.symm ▸ G.sym hcd)
  obtain ⟨x,hx,he,hgap⟩ := ht a ha b hb c hc d hd (hne _ _ hab)
    (hne _ _ hbc) (hne _ _ hcd) hac hbd had (edges b hb c hc hbc)
    (units b hb) (units c hc) (units a ha) (units d hd)
    (corners a ha c hc hac hnac) (corners b hb d hd hbd hnbd) 1 (1/2) (-1/2) (-1)
  rcases hgap with hgap | hgap
  · linarith [edges c hc d hd hcd x hx,hn x hx a]
  · linarith [edges a ha b hb hab x hx,hn x hx d]

/-- Inputs from the geometric problem. The family P is indexed by
coordinate faces, embedded by padding zero coordinates.

The two endpoint assumptions 'top' and 'simplex' encode the consequences
of the geometric facet test in the edgeless and complete cases. They
are not conclusions of the graph argument alone. -/
structure CoordinateData (S : Finset V) (P : Finset V → Set (V → ℝ)) : Prop where
  cv : ∀ T ⊆ S, Convex ℝ (P T)
  pos : ∀ T ⊆ S, ∀ x ∈ P T, ∀ i, 0 ≤ x i
  supp : ∀ T ⊆ S, ∀ x ∈ P T, ∀ i, i ∉ T → x i = 0
  proj : ∀ T ⊆ S, ∀ U ⊂ T, ∀ x ∈ P T, restrictTo U x ∈ P U
  incl : ∀ T ⊆ S, ∀ U ⊂ T, P U ⊆ P T
  units : ∀ i ∈ S, oneAt i ∈ P S
  corners : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ G.E i j → oneAt i + oneAt j ∈ P S
  edges : ∀ i ∈ S, ∀ j ∈ S, G.E i j → ∀ x ∈ P S, x i + x j ≤ 1
  four : FourTest S (P S)
  top : ∀ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, ¬ G.E i j) →
    (fun i => if i ∈ T then (1 : ℝ) else 0) ∈ P T
  simplex : ∀ T ⊆ S, G.Clique T → ∀ x ∈ P T, ∑ i ∈ T, x i ≤ 1

/-- All-dimensional induction on coordinate faces, conditional on the
explicit geometric tests in CoordinateData. -/
theorem coordinate_classification {S : Finset V} {P : Finset V → Set (V → ℝ)}
    (H : G.CoordinateData S P) :
    G.Good S ∧ (∀ T ⊆ S, P T = G.stable T) := by
  have hG := G.good_of_four H.units H.corners H.edges (H.pos S (Finset.Subset.refl S)) H.four
  refine ⟨hG,?_⟩
  intro T ht
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    apply Set.Subset.antisymm
    · rw [G.stable_eq_poly T (G.good_subset hG ht)]
      intro x hx
      refine ⟨H.supp T ht x hx, H.pos T ht x hx, ?_⟩
      intro C hC hc
      by_cases he : C = T
      · subst C
        exact H.simplex T ht hc x hx
      have hcs : C ⊂ T := ⟨hC,fun hh => he (Finset.Subset.antisymm hC hh)⟩
      have hpr := H.proj T ht C hcs x hx
      rw [ih C hcs (hC.trans ht)] at hpr
      have hsum := (G.stable_le_poly C hpr).2.2 C (Finset.Subset.refl C) hc
      unfold restrictTo at hsum
      rwa [Finset.sum_ite_of_true (fun _ hi => hi)] at hsum
    apply convexHull_min _ (H.cv T ht)
    rintro x ⟨hs,hb,ha⟩
    by_cases hz : ∃ i ∈ T, x i = 0
    · obtain ⟨k,hk,hxk⟩ := hz
      apply H.incl T ht _ (Finset.erase_ssubset hk)
      rw [ih _ (Finset.erase_ssubset hk) ((Finset.erase_subset _ _).trans ht)]
      apply subset_convexHull
      refine ⟨?_,hb,ha⟩
      intro v hv
      by_cases hkv : v = k
      · exact hkv.symm ▸ hxk
      exact hs v (fun h => hv (Finset.mem_erase.mpr ⟨hkv,h⟩))
    push Not at hz
    have htop : x = fun i => if i ∈ T then (1 : ℝ) else 0 := by
      funext i
      split
      · rename_i hi
        exact (hb i).resolve_left (hz i hi)
      · rename_i hi
        exact hs i hi
    have hed : ∀ i ∈ T, ∀ j ∈ T, ¬ G.E i j := by
      intro i hi j hj hij
      exact hz j hj ((ha i j hij).resolve_left (hz i hi))
    rw [htop]
    exact H.top T ht hed


/-- Finite upper-halfspace representation of a normalized coordinate face.
The contact condition is the geometric statement that the top of each
coordinate is attained at a point lying on all non-coordinate facets.
It follows from the extremal-pair condition by perturbing a coordinate
objective to a generic positive objective. -/
structure Roof (T : Finset V) (P : Set (V → ℝ)) where
  normals : Finset (V → ℝ)
  test : ∀ x : V → ℝ, (∀ i, i ∉ T → x i = 0) → (∀ i, 0 ≤ x i) →
    (x ∈ P ↔ ∀ w ∈ normals, ∑ i ∈ T, w i * x i ≤ 1)
  cap : ∀ x ∈ P, ∀ i ∈ T, x i ≤ 1
  contact : ∀ i ∈ T, ∃ x ∈ P, x i = 1 ∧ ∀ w ∈ normals, ∑ j ∈ T, w j * x j = 1

variable {T : Finset V} {P : Set (V → ℝ)}

theorem Roof.bound (A : Roof T P) (hn : ∀ x ∈ P, ∀ i, 0 ≤ x i)
    (hz : ∀ x ∈ P, ∀ i, i ∉ T → x i = 0)
    {w : V → ℝ} (hw : w ∈ A.normals) {x : V → ℝ} (hx : x ∈ P) :
    ∑ i ∈ T, w i * x i ≤ 1 := (A.test x (hz x hx) (hn x hx)).mp hx w hw

theorem Roof.axis (A : Roof T P) {i : V} (hi : i ∈ T) :
    ∃ w ∈ A.normals, 1 ≤ w i := by
  by_contra! hbad
  have hsc : ∃ c : ℝ, 1 < c ∧ ∀ w ∈ A.normals, w i * c ≤ 1 := by
    rcases A.normals.eq_empty_or_nonempty with he | hn
    · exact ⟨2, by norm_num,by simp [he]⟩
    obtain ⟨w,hw,hm⟩ := A.normals.exists_max_image (fun v => v i) hn
    have hw' := hbad w hw
    obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hw' zero_lt_one)
    have hr0 : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr
    refine ⟨1/r, (one_lt_div hr0).mpr hr',?_⟩
    intro v hv
    rw [← mul_div_assoc, mul_one,div_le_iff₀ hr0]
    linarith [hm v hv,le_max_left (w i) 0]
  obtain ⟨c,hc,hcw⟩ := hsc
  let x := fun j : V => if j = i then c else (0 : ℝ)
  have hz : ∀ j, j ∉ T → x j = 0 :=
    fun j hj => if_neg (fun he : j = i => hj (he.symm ▸ hi))
  have hn : ∀ j, 0 ≤ x j := by
    intro j
    unfold x
    split <;> linarith
  have hx : x ∈ P := by
    apply (A.test x hz hn).mpr
    intro w hw
    rw [Finset.sum_eq_single_of_mem i hi]
    · simpa [x] using hcw w hw
    · intro j _ hji
      simp [x,hji]
  have h := A.cap x hx i hi
  simp [x] at h
  exact (not_le.mpr hc) h

theorem Roof.cube (A : Roof T P)
    (hn : ∀ x ∈ P, ∀ i, 0 ≤ x i) (hz : ∀ x ∈ P, ∀ i, i ∉ T → x i = 0)
    (hu : ∀ i ∈ T, oneAt i ∈ P)
    (hp : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → oneAt i + oneAt j ∈ P) :
    (fun i => if i ∈ T then (1 : ℝ) else 0) ∈ P := by
  rcases T.eq_empty_or_nonempty with he | hT
  · apply (A.test _ (by simp [he]) (by simp [he])).mpr
    simp [he]
  obtain ⟨v,hv⟩ := hT
  obtain ⟨x,hx,_,hcontact⟩ := A.contact v hv
  have hxe : x = fun i => if i ∈ T then (1 : ℝ) else 0 := by
    funext i
    split
    · rename_i hi
      obtain ⟨w,hw,hw'⟩ := A.axis hi
      have hwi : w i = 1 := by
        have h := A.bound hn hz hw (hu i hi)
        rw [Finset.sum_eq_single_of_mem i hi] at h
        · exact le_antisymm (by simpa [oneAt] using h) hw'
        · intro j _ hji
          simp [oneAt,hji]
      have hneg (j : V) (hj : j ∈ T) (hji : j ≠ i) : w j ≤ 0 := by
        have h := A.bound hn hz hw (hp i hi j hj hji.symm)
        simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib] at h
        have piece (k : V) (hk : k ∈ T) :
            (∑ z ∈ T, w z * oneAt k z) = w k := by
          rw [Finset.sum_eq_single_of_mem k hk]
          · simp [oneAt]
          · intro l _ hlk
            simp [oneAt,hlk]
        rw [piece i hi,piece j hj,hwi] at h
        linarith
      have hsum : (∑ j ∈ T, w j * x j) ≤ ∑ j ∈ T, if j = i then x i else 0 := by
        apply Finset.sum_le_sum
        intro j hj
        split
        · rename_i he
          simp [he,hwi]
        · rename_i hji
          exact mul_nonpos_of_nonpos_of_nonneg (hneg j hj hji) (hn x hx j)
      rw [hcontact w hw, Finset.sum_ite_eq', if_pos hi] at hsum
      exact le_antisymm (A.cap x hx i hi) hsum
    · exact hz x hx i (by assumption)
  exact hxe ▸ hx

theorem Roof.simplex (A : Roof T P)
    (hn : ∀ x ∈ P, ∀ i, 0 ≤ x i) (hz : ∀ x ∈ P, ∀ i, i ∉ T → x i = 0)
    (hp : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ x ∈ P, x i + x j ≤ 1) :
    ∀ x ∈ P, ∑ i ∈ T, x i ≤ 1 := by
  intro x hx
  rcases T.eq_empty_or_nonempty with he | hT
  · simp [he]
  obtain ⟨v,hv⟩ := hT
  obtain ⟨w, hw,_⟩ := A.axis hv
  have hw1 : ∀ i ∈ T, w i = 1 := by
    intro i hi
    obtain ⟨y,hy,hyi,hc⟩ := A.contact i hi
    have h := hc w hw
    rw [Finset.sum_eq_single_of_mem i hi,hyi,mul_one] at h
    · exact h
    intro j hj hji
    have hj0 : y j = 0 := by linarith [hp j hj i hi hji y hy, hn y hy j]
    simp [hj0]
  have h := A.bound hn hz hw hx
  exact le_trans (Finset.sum_le_sum (fun i hi => by simp [hw1 i hi])) h


theorem Roof.pair {i j : V} (hij : i ≠ j) (A : Roof {i,j} P)
    (hn : ∀ x ∈ P, ∀ k, 0 ≤ x k)
    (hz : ∀ x ∈ P, ∀ k, k ∉ ({i,j} : Finset V) → x k = 0)
    (hu : oneAt i ∈ P) (hv : oneAt j ∈ P) (he : oneAt i + oneAt j ∉ P) :
    ∀ x ∈ P, x i + x j ≤ 1 := by
  have hi : i ∈ ({i,j} : Finset V) := by simp
  have hj : j ∈ ({i,j} : Finset V) := by simp
  obtain ⟨u,hu',hu1,hcu⟩ := A.contact i hi
  obtain ⟨v,hv',hv1,hcv⟩ := A.contact j hj
  have hvlt : v i < 1 := by
    refine lt_of_le_of_ne (A.cap v hv' i hi) ?_
    intro hvi
    have hin : oneAt i + oneAt j = v := by
      funext k
      by_cases hki : k = i
      · simp [oneAt,hki,hvi,hij]
      by_cases hkj : k = j
      · simp [oneAt,hkj,hv1,hij.symm]
      have h0 := hz v hv' k (by simp [hki,hkj])
      simp [oneAt,hki,hkj,h0]
    exact he (hin.symm ▸ hv')
  obtain ⟨w, hw, hw1⟩ := A.axis hi
  obtain ⟨z, hz', hz1⟩ := A.axis hj
  have hwi : w i = 1 := by
    have h := A.bound hn hz hw hu
    simp [hij,oneAt] at h
    exact le_antisymm h hw1
  have hzj : z j = 1 := by
    have h := A.bound hn hz hz' hv
    simp [oneAt,hij.symm] at h
    exact le_antisymm h hz1
  have hwj : 0 < w j := by
    have h := hcv w hw
    simp [hij,hwi,hv1] at h
    linarith
  have hu0 : u j = 0 := by
    have h := hcu w hw
    simp only [Finset.sum_pair hij,hwi,hu1,mul_one] at h
    exact (mul_eq_zero.mp (by linarith : w j * u j = 0)).resolve_left hwj.ne'
  have hzi : z i = 1 := by
    have h := hcu z hz'
    simpa [Finset.sum_pair,hij,hu1,hu0] using h
  intro x hx
  have h := A.bound hn hz hz' hx
  simpa [Finset.sum_pair,hij,hzi,hzj] using h

def graphOf (P : Set (V → ℝ)) : Graph V where
  E i j := i ≠ j ∧ oneAt i + oneAt j ∉ P
  sym := fun h => ⟨h.1.symm,by rw [add_comm]; exact h.2⟩
  loop := fun i h => h.1 rfl

def face (P : Set (V → ℝ)) (T : Finset V) : Set (V → ℝ) :=
  {x | x ∈ P ∧ ∀ i, i ∉ T → x i = 0}

/-- A normalized anti-blocking set. Geometry only enters through the
explicit FourTest and the upper-facet description with contact on every
coordinate face. No graph-theoretic hypothesis occurs in the theorem. -/
theorem anti_blocking {S : Finset V}
    (cv : Convex ℝ P)
    (hn : ∀ x ∈ P, ∀ i, 0 ≤ x i)
    (hs : ∀ x ∈ P, ∀ i, i ∉ S → x i = 0)
    (hu : ∀ i ∈ S, oneAt i ∈ P)
    (down : ∀ x ∈ P, ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ x i) → y ∈ P)
    (ht : FourTest S P)
    (roof : ∀ T ⊆ S, Roof T (face P T)) :
    (graphOf P).Good S ∧ P = (graphOf P).stable S := by
  have hface : face P S = P :=
    Set.Subset.antisymm (fun _ h => h.1) (fun x hx => ⟨hx,hs x hx⟩)
  have proj (T : Finset V) (x : V → ℝ) (hx : x ∈ P) :
      restrictTo T x ∈ face P T := by
    refine ⟨down x hx _ ?_ ?_,fun _ hi => if_neg hi⟩
    · intro i
      unfold restrictTo
      split
      · exact hn x hx i
      · exact le_rfl
    · intro i
      unfold restrictTo
      split
      · exact le_rfl
      · exact hn x hx i
  have unit (T : Finset V) (hT : T ⊆ S) (i : V) (hi : i ∈ T) :
      oneAt i ∈ face P T := by
    refine ⟨hu i (hT hi),fun j hj => ?_⟩
    exact if_neg (fun h : j = i => hj (h.symm ▸ hi))
  have corner (T : Finset V) (i : V) (hi : i ∈ T) (j : V) (hj : j ∈ T)
      (hij : i ≠ j) (h : ¬ (graphOf P).E i j) : oneAt i + oneAt j ∈ face P T := by
    refine ⟨by_contra (fun he => h ⟨hij,he⟩),?_⟩
    intro k hk
    have hki : k ≠ i := fun he => hk (he.symm ▸ hi)
    have hkj : k ≠ j := fun he => hk (he.symm ▸ hj)
    simp [oneAt,hki,hkj]
  have hp (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ S)
      (he : (graphOf P).E i j) (x : V → ℝ) (hx : x ∈ P) : x i + x j ≤ 1 := by
    have hu' : ({i,j} : Finset V) ⊆ S := Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hj⟩
    have hpair := (roof _ hu').pair he.1 (fun y hy => hn y hy.1)
      (fun _ hy => hy.2) (unit _ hu' i (by simp)) (unit _ hu' j (by simp))
      (fun hm => he.2 hm.1) _ (proj _ x hx)
    simpa [restrictTo] using hpair
  have H : (graphOf P).CoordinateData S (face P) := by
    constructor
    · rintro T _ x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
      exact ⟨cv hx hy ha hb hab,fun i hi => by simp [hx' i hi,hy' i hi]⟩
    · exact fun _ _ x hx => hn x hx.1
    · exact fun _ _ _ hx => hx.2
    · exact fun _ _ U _ x hx => proj U x hx.1
    · exact fun _ _ _ hU _ hx => ⟨hx.1,fun i hi => hx.2 i (fun h => hi (hU.1 h))⟩
    · exact unit S (Finset.Subset.refl S)
    · exact corner S
    · exact fun i hi j hj he x hx => hp i hi j hj he x hx.1
    · rw [hface]; exact ht
    · intro T hT hed
      exact (roof T hT).cube (fun x hx => hn x hx.1) (fun _ hx => hx.2)
        (unit T hT) (fun i hi j hj hij => corner T i hi j hj hij (hed i hi j hj))
    · intro T hT hcl
      exact (roof T hT).simplex (fun x hx => hn x hx.1) (fun _ hx => hx.2)
        (fun i hi j hj hij x hx => hp i (hT hi) j (hT hj) (hcl i hi j hj hij) x hx.1)
  obtain ⟨hg,hst⟩ := (graphOf P).coordinate_classification H
  exact ⟨hg,hface.symm.trans (hst S (Finset.Subset.refl S))⟩

#print axioms nesting
#print axioms decompose
#print axioms threshold
#print axioms stable_eq_poly
#print axioms reconstruct
#print axioms good_of_four
#print axioms coordinate_classification
#print axioms Roof.axis
#print axioms Roof.cube
#print axioms Roof.simplex
#print axioms Roof.pair
#print axioms anti_blocking
end Graph
end MakaiGraph
