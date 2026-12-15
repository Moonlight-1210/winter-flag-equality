import WinterPolarity
import WinterHanner

/-!
Hanner duality in possibly lower-dimensional, nonorthogonal summands.
The representing subspace D is any subspace restricting bijectively to
the linear functions on P. Orthogonality of the summands is unnecessary.
-/
noncomputable section
open Set
open scoped Classical RealInnerProductSpace Pointwise
namespace Winter
open Makai
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P Q : Set E} {D : Submodule ℝ E}

/-- The polar relative to a space of representatives. -/
def relativePolar (D : Submodule ℝ E) (P : Set E) : Set E := (D : Set E) ∩ polar P

/-- Each linear functional on the span of P has a unique representative
in D, expressed using the ambient inner product. -/
structure Represents (D : Submodule ℝ E) (P : Set E) : Prop where
  realize : ∀ x : E, ∃ d ∈ D, ∀ p ∈ P, ⟪p,d⟫ = ⟪p,x⟫
  faithful : ∀ d ∈ D, (∀ p ∈ P, ⟪p,d⟫ = 0) → d = 0

def annihilate (D : Submodule ℝ E) (Q : Set E) : Submodule ℝ E where
  carrier := {d | d ∈ D ∧ ∀ q ∈ Q, ⟪q,d⟫ = 0}
  zero_mem' := ⟨D.zero_mem,by simp⟩
  add_mem' hx hy := ⟨D.add_mem hx.1 hy.1,fun q hq => by
    rw [inner_add_right,hx.2 q hq,hy.2 q hq,add_zero]⟩
  smul_mem' t _ hx := ⟨D.smul_mem t hx.1,fun q hq => by
    rw [real_inner_smul_right,hx.2 q hq,mul_zero]⟩

namespace Represents

theorem full (hp : Submodule.span ℝ P = ⊤) : Represents (⊤ : Submodule ℝ E) P where
  realize x := ⟨x,Submodule.mem_top,fun _ _ => rfl⟩
  faithful d _ h := by
    have hs : Submodule.span ℝ P ≤ LinearMap.ker ((innerₗ E).flip d) :=
      Submodule.span_le.mpr fun p hp => h p hp
    rw [hp] at hs
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hs (Submodule.mem_top (x := d)))

theorem unique (h : Represents D P) {x y : E} (hx : x ∈ D) (hy : y ∈ D)
    (he : ∀ p ∈ P, ⟪p,x⟫ = ⟪p,y⟫) : x = y := by
  apply sub_eq_zero.mp
  exact h.faithful _ (D.sub_mem hx hy) fun p hp => by rw [inner_sub_right,he p hp,sub_self]

/-- A larger set does not change the representation condition if it
contains P and lies in its linear span. -/
theorem change_set (h : Represents D P) (h₁ : P ⊆ Q) (h₂ : Q ⊆ Submodule.span ℝ P) :
    Represents D Q where
  realize x := by
    obtain ⟨d,hd,he⟩ := h.realize x
    have hs : Submodule.span ℝ P ≤ LinearMap.ker ((innerₗ E).flip (d-x)) :=
      Submodule.span_le.mpr fun p hp => (show ⟪p,d-x⟫ = 0 by rw [inner_sub_right,he p hp,sub_self])
    exact ⟨d,hd,fun q hq => sub_eq_zero.mp (by
      rw [← inner_sub_right]
      exact hs (h₂ hq))⟩
  faithful d hd he := h.faithful _ hd (fun p hp => he p (h₁ hp))

variable [FiniteDimensional ℝ E]

theorem left (h : Represents D (P ∪ Q))
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q)) :
    Represents (annihilate D Q) P where
  realize x := by
    obtain ⟨v,hv,hv'⟩ := Hanner.glue hd ((innerₗ E).flip x) 0
    obtain ⟨y,hy⟩ := (InnerProductSpace.toDual ℝ E).surjective v.toContinuousLinearMap
    obtain ⟨d,hd,he⟩ := h.realize y
    have hw (z : E) (hz : z ∈ P ∪ Q) : ⟪z,d⟫ = v z := by
      rw [he z hz,real_inner_comm]
      exact congrArg (fun l : StrongDual ℝ E => l z) hy
    exact ⟨d,⟨hd,fun q hq => (hw q (Or.inr hq)).trans (hv' q hq)⟩,
      fun p hp => (hw p (Or.inl hp)).trans (hv p hp)⟩
  faithful d hd he := h.faithful _ hd.1 fun z hz => hz.elim (he z) (hd.2 z)

theorem right (h : Represents D (P ∪ Q))
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q)) :
    Represents (annihilate D P) Q :=
  left (by rw [union_comm]; exact h) hd.symm

omit [FiniteDimensional ℝ E] in
theorem disjoint (h : Represents D (P ∪ Q)) :
    Disjoint (annihilate D Q) (annihilate D P) := by
  rw [Submodule.disjoint_def]
  exact fun x hx hy => h.faithful _ hx.1 fun z hz => hz.elim (hy.2 z) (hx.2 z)

omit [FiniteDimensional ℝ E] in
theorem disjoint_span (h : Represents D (P ∪ Q)) :
    Disjoint (Submodule.span ℝ (relativePolar (annihilate D Q) P))
      (Submodule.span ℝ (relativePolar (annihilate D P) Q)) :=
  h.disjoint.mono (Submodule.span_le.mpr fun _ hx => hx.1)
    (Submodule.span_le.mpr fun _ hx => hx.1)

theorem split (h : Represents D (P ∪ Q))
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q)) {x : E} (hx : x ∈ D) :
    ∃ a ∈ annihilate D Q, ∃ b ∈ annihilate D P, a + b = x := by
  obtain ⟨a,ha,he⟩ := (h.left hd).realize x
  refine ⟨a,ha,x-a,⟨D.sub_mem hx ha.1,?_⟩,add_sub_cancel _ _⟩
  intro p hp
  rw [inner_sub_right,he p hp,sub_self]


theorem free_dual (h : Represents D (P ∪ Q))
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q)) :
    relativePolar D (convexHull ℝ (P ∪ Q)) =
      relativePolar (annihilate D Q) P + relativePolar (annihilate D P) Q := by
  rw [relativePolar,polar_hull]
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := h.split hd hx.1
    refine Set.mem_add.mpr ⟨a,⟨ha,fun p hp => ?_⟩,b,⟨hb,fun q hq => ?_⟩,rfl⟩
    · simpa only [inner_add_right,hb.2 p hp,add_zero] using hx.2 p (Or.inl hp)
    simpa only [inner_add_right,ha.2 q hq,zero_add] using hx.2 q (Or.inr hq)
  intro hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hx
  refine ⟨D.add_mem ha.1.1 hb.1.1,fun z hz => ?_⟩
  rw [inner_add_right]
  rcases hz with hp|hq
  · rw [hb.1.2 z hp,add_zero]
    exact ha.2 z hp
  rw [ha.1.2 z hq,zero_add]
  exact hb.2 z hq

omit [FiniteDimensional ℝ E] in
private theorem scaled (h : Represents D P) (hs : ∀ p ∈ P, -p ∈ P)
    {a : E} (ha : a ∈ D) {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ p ∈ P, ⟪p,a⟫ ≤ r) : ∃ u ∈ relativePolar D P, r • u = a := by
  rcases hr.eq_or_lt with he|hp
  · have hz : a = 0 := h.faithful a ha fun p hP => by
      have hn := hb (-p) (hs p hP)
      rw [inner_neg_left] at hn
      linarith [hb p hP]
    exact ⟨0,⟨D.zero_mem,fun _ _ => by simp⟩,by rw [smul_zero,hz]⟩
  refine ⟨r⁻¹ • a,⟨D.smul_mem _ ha,?_⟩,smul_inv_smul₀ hp.ne' a⟩
  intro p hP
  rw [real_inner_smul_right,inv_mul_le_iff₀ hp,mul_one]
  exact hb p hP

theorem product_dual (h : Represents D (P ∪ Q))
    (hd : Disjoint (Submodule.span ℝ P) (Submodule.span ℝ Q))
    (hp : Hanner P) (hq : Hanner Q) :
    relativePolar D (P + Q) =
      convexHull ℝ (relativePolar (annihilate D Q) P ∪ relativePolar (annihilate D P) Q) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a,ha,b,hb,hx'⟩ := h.split hd hx.1
    obtain ⟨p,hp',hm⟩ := hp.central.compact.exists_isMaxOn
      ⟨0,hp.central.zero⟩ (show Continuous (fun z => ⟪z,a⟫) by fun_prop).continuousOn
    have hm' (z : E) (hz : z ∈ P) : ⟪z,a⟫ ≤ ⟪p,a⟫ := hm hz
    have h₁ : 0 ≤ ⟪p,a⟫ := by simpa using hm' 0 hp.central.zero
    have hn (z : E) (hz : z ∈ Q) : ⟪z,b⟫ ≤ 1 - ⟪p,a⟫ := by
      have := hx.2 (p+z) (Set.mem_add.mpr ⟨p,hp',z,hz,rfl⟩)
      rw [← hx',inner_add_left,inner_add_right,inner_add_right,
        ha.2 z hz,hb.2 p hp',add_zero,zero_add] at this
      linarith
    have h₂ : 0 ≤ 1 - ⟪p,a⟫ := by simpa using hn 0 hq.central.zero
    obtain ⟨u,hu,hu'⟩ := (h.left hd).scaled hp.central.symm ha h₁ hm'
    obtain ⟨v,hv,hv'⟩ := (h.right hd).scaled hq.central.symm hb h₂ hn
    rw [← hx',← hu',← hv']
    let R := relativePolar (annihilate D Q) P ∪ relativePolar (annihilate D P) Q
    exact convex_convexHull ℝ R (subset_convexHull ℝ R (Or.inl hu))
      (subset_convexHull ℝ R (Or.inr hv)) h₁ h₂ (by ring)
  apply convexHull_min _ (D.convex.inter (polar_convex _))
  intro x hx
  rcases hx with hx|hx
  · refine ⟨hx.1.1,?_⟩
    intro z hz
    obtain ⟨p,hp,q,hq,rfl⟩ := Set.mem_add.mp hz
    rw [inner_add_left,hx.1.2 q hq,add_zero]
    exact hx.2 p hp
  refine ⟨hx.1.1,?_⟩
  intro z hz
  obtain ⟨p,hp,q,hq,rfl⟩ := Set.mem_add.mp hz
  rw [inner_add_left,hx.1.2 p hp,zero_add]
  exact hx.2 q hq

omit [FiniteDimensional ℝ E] in
theorem shrink (h : Represents D Q) (h₁ : P ⊆ Q) (h₂ : Q ⊆ Submodule.span ℝ P) :
    Represents D P where
  realize x := by
    obtain ⟨d,hd,he⟩ := h.realize x
    exact ⟨d,hd,fun p hp => he p (h₁ hp)⟩
  faithful d hd he := by
    have hs : Submodule.span ℝ P ≤ LinearMap.ker ((innerₗ E).flip d) :=
      Submodule.span_le.mpr fun p hp => he p hp
    exact h.faithful d hd (fun q hq => hs (h₂ hq))

omit [FiniteDimensional ℝ E] in
theorem of_hull (h : Represents D (convexHull ℝ P)) : Represents D P :=
  h.shrink (subset_convexHull ℝ _) (convexHull_min Submodule.subset_span
    (Submodule.span ℝ P).convex)

omit [FiniteDimensional ℝ E] in
theorem of_add (h : Represents D (P + Q)) (hp : (0:E) ∈ P) (hq : (0:E) ∈ Q) :
    Represents D (P ∪ Q) := by
  apply h.shrink
  · rintro x (hx|hx)
    · exact Set.mem_add.mpr ⟨x,hx,0,hq,add_zero _⟩
    exact Set.mem_add.mpr ⟨0,hp,x,hx,zero_add _⟩
  intro x hx
  obtain ⟨p,hp,q,hq,rfl⟩ := Set.mem_add.mp hx
  exact Submodule.add_mem _ (Submodule.subset_span (Or.inl hp))
    (Submodule.subset_span (Or.inr hq))

omit [FiniteDimensional ℝ E] in
theorem point_dual (h : Represents D {(0:E)}) : relativePolar D {0} = {(0:E)} := by
  ext x
  exact ⟨fun hx => h.faithful x hx.1 (by simp),fun hx => by
    obtain rfl : x = 0 := hx
    exact ⟨D.zero_mem,fun _ _ => by simp⟩⟩

omit [FiniteDimensional ℝ E] in
theorem segment_dual (x : E) (h : Represents D (convexHull ℝ ({x,-x} : Set E))) :
    Hanner (relativePolar D (convexHull ℝ ({x,-x} : Set E))) := by
  by_cases h0 : x = 0
  · simp [h0] at h ⊢
    rw [h.point_dual]
    exact .point
  have hne : ⟪x,x⟫ ≠ 0 := (inner_self_eq_zero (𝕜 := ℝ)).not.mpr h0
  have hs := h.of_hull
  obtain ⟨v,hv,he⟩ := hs.realize (⟪x,x⟫⁻¹ • x)
  have h1 : ⟪x,v⟫ = 1 := by
    rw [he x (mem_insert _ _),real_inner_smul_right,inv_mul_cancel₀ hne]
  rw [relativePolar,polar_hull]
  suffices (D : Set E) ∩ polar ({x,-x} : Set E) = convexHull ℝ ({v,-v} : Set E) by
    rw [this]
    exact .segment v
  apply Subset.antisymm
  · intro y hy
    let t := ⟪x,y⟫
    have hu : t ≤ 1 := hy.2 x (mem_insert _ _)
    have hl : -t ≤ 1 := by
      simpa only [t,inner_neg_left] using hy.2 (-x) (by simp)
    have heq : ((1+t)/2) • v + ((1-t)/2) • (-v) = y := by
      apply hs.unique (D.add_mem (D.smul_mem _ hv) (D.smul_mem _ (D.neg_mem hv))) hy.1
      intro z hz
      have hx : ⟪x,((1+t)/2) • v + ((1-t)/2) • (-v)⟫ = ⟪x,y⟫ := by
        rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_neg_right,h1]
        change _ = t
        ring
      rcases hz with rfl|rfl
      · exact hx
      rw [inner_neg_left,inner_neg_left,hx]
    rw [← heq]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp : v ∈ ({v,-v}: Set E)))
      (subset_convexHull ℝ _ (by simp : -v ∈ ({v,-v}: Set E)))
      (by linarith) (by linarith) (by ring)
  apply convexHull_min _ (D.convex.inter (polar_convex _))
  rintro w (rfl|rfl)
  · refine ⟨hv,?_⟩
    rintro z (rfl|rfl) <;> simp [h1]
  refine ⟨D.neg_mem hv,?_⟩
  rintro z (rfl|rfl) <;> simp [h1]

end Represents
variable [FiniteDimensional ℝ E]

theorem Hanner.relative_polar (h : Hanner P) (hd : Represents D P) :
    Hanner (relativePolar D P) := by
  induction h generalizing D with
  | point =>
    rw [hd.point_dual]
    exact .point
  | segment x => exact Represents.segment_dual x hd
  | product hp hq hi ihp ihq =>
    have h := hd.of_add hp.central.zero hq.central.zero
    rw [h.product_dual hi hp hq]
    exact .free (ihp (h.left hi)) (ihq (h.right hi)) h.disjoint_span
  | free hp hq hi ihp ihq =>
    have h := hd.of_hull
    rw [h.free_dual hi]
    exact .product (ihp (h.left hi)) (ihq (h.right hi)) h.disjoint_span

theorem Hanner.polar_of_span (h : Hanner P) (hs : Submodule.span ℝ P = ⊤) :
    Hanner (polar P) := by
  simpa [relativePolar] using h.relative_polar (Represents.full hs)

#print axioms Represents.free_dual
#print axioms Represents.product_dual
#print axioms Hanner.relative_polar
#print axioms Hanner.polar_of_span
end Winter




