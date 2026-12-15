import NumericalRealization

/-!
Continuous affine retractions of the genuine compact state space.
The target is the closed convex hull of evaluations on a subset.
We only need to know the norm of the boundary restriction map.
The pullback argument does not assume that the retraction extends
to a linear map on the ambient weak-star dual.
-/
noncomputable section
open Set
namespace Winter.Numerical.States
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] (D : X →ₗᵢ[ℝ] C(M,ℝ))

def hull (s : Set M) : Set (WeakDual ℝ X) := closure (convexHull ℝ (point D '' s))

theorem hull_sub {s : Set M} : hull D s ⊆ K D :=
  closure_mono (convexHull_mono (image_subset_range _ _))

theorem point_hull {s : Set M} {i : M} (hi : i ∈ s) : point D i ∈ hull D s :=
  subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ hi))

theorem hull_bound {s : Set M} {p : WeakDual ℝ X} (hp : p ∈ hull D s)
    {u : X} {a b : ℝ} (h : ∀ x ∈ s, D u x ∈ Icc a b) : p u ∈ Icc a b := by
  have hs : point D '' s ⊆ weakEval u ⁻¹' Icc a b := by
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  exact closure_minimal (convexHull_min hs ((convex_Icc _ _).linear_preimage (weakEval u).toLinearMap))
    (isClosed_Icc.preimage (weakEval u).continuous) hp

theorem hull_exposed {s : Set M} (hs : s.Nonempty) {x : X}
    (h : ∀ i ∈ s, D x i = 1) (ht : ∀ i ∉ s, D x i < 1) : IsExposed ℝ (K D) (hull D s) := by
  obtain ⟨p,hp⟩ := hs
  let F := (weakEval x).toExposed (K D)
  have hF : IsExposed ℝ (K D) F := ContinuousLinearMap.toExposed.isExposed
  have hsub : point D '' s ⊆ F := by
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨point_mem D i,fun y hy => ?_⟩
    rw [eval_point,h i hi]
    exact (between D hy (u := x) (a := -‖x‖) (b := 1) (by
      intro j
      refine ⟨?_,?_⟩
      · apply (abs_le.mp (show |D x j| ≤ ‖x‖ from ?_)).1
        rw [← Real.norm_eq_abs]
        exact ((D x).norm_coe_le_norm j).trans_eq (D.norm_map x)
      by_cases hj : j ∈ s
      · exact (h j hj).le
      exact (ht j hj).le)).2
  have hext : F.extremePoints ℝ ⊆ point D '' s := by
    intro z hz
    obtain ⟨i,rfl⟩ := extreme_subset D (hF.isExtreme.extremePoints_subset_extremePoints hz)
    have hh : weakEval x (point D p) ≤ weakEval x (point D i) := hz.1.2 _ (point_mem D p)
    rw [eval_point,eval_point,h p hp] at hh
    exact ⟨i,by_contra fun hn => (ht i hn).not_ge hh,rfl⟩
  have he : hull D s = F := by
    apply (closure_minimal (convexHull_min hsub (hF.convex (convex D)))
      (hF.isCompact (compact D)).isClosed).antisymm
    calc F = closure (convexHull ℝ (F.extremePoints ℝ)) :=
            (closure_convexHull_extremePoints (hF.isCompact (compact D)) (hF.convex (convex D))).symm
         _ ⊆ hull D s := closure_mono (convexHull_mono hext)
  rw [he]
  exact hF

def AffineRetract (F : Set (WeakDual ℝ X)) : Prop :=
  F ⊆ K D ∧ ∃ R : C(K D,WeakDual ℝ X), (∀ p, R p ∈ F) ∧ (∀ p, p.val ∈ F → R p = p.val) ∧
    ∀ p q r : K D, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      r.val = a • p.val + b • q.val → R r = a • R p + b • R q

def Restriction (s : Set M) (B : X →L[ℝ] Y) : Prop :=
  ∀ x : X, ∀ t : ℝ, 0 ≤ t → (‖B x‖ ≤ t ↔ ∀ i ∈ s, |D x i| ≤ t)

variable {D} {s : Set M} {B : X →L[ℝ] Y}
    (hB : Restriction D s B)

include hB in
theorem restrict_eq_iff {x y : X} : B x = B y ↔ ∀ i ∈ s, D x i = D y i := by
  rw [← sub_eq_zero,← map_sub,← norm_le_zero_iff,hB _ 0 le_rfl]
  simp [sub_eq_zero]

include hB in
theorem eval_restrict {x y : X} (he : B x = B y) {p : WeakDual ℝ X} (hp : p ∈ hull D s) :
    p x = p y := by
  have h := hull_bound D hp (u := x-y) (a := 0) (b := 0) (by
    intro i hi
    rw [map_sub,ContinuousMap.sub_apply,(restrict_eq_iff hB).mp he i hi]
    simp)
  rw [map_sub] at h
  exact sub_eq_zero.mp (le_antisymm h.2 h.1)

include hB in
theorem retract_of_lift (hs : s.Nonempty) {e : X} (he : D e = 1)
    (T : Y →L[ℝ] X) (ht : ‖T‖ ≤ 1) (hT : ∀ y, B (T y) = y) (hu : T (B e) = e) :
    AffineRetract D (hull D s) := by
  let R : C(K D,WeakDual ℝ X) :=
    ⟨fun p => StrongDual.toWeakDual (p.val.toStrongDual.comp (T.comp B)),
      WeakDual.continuous_of_continuous_eval
        (fun u => (weakEval (T (B u))).continuous.comp continuous_subtype_val)⟩
  have hR (p : K D) (x : X) : weakEval x (R p) = p.val (T (B x)) := rfl
  refine ⟨hull_sub D,R,?_,?_,?_⟩
  · intro p
    by_contra hn
    obtain ⟨l,t,hl,ht'⟩ := geometric_hahn_banach_closed_point
      ((convex_convexHull ℝ (point D '' s)).closure) isClosed_closure hn
    obtain ⟨x,rfl⟩ := weakEval_surj l
    have h₁ (i) (hi : i ∈ s) : D x i ≤ t := (hl _ (point_hull D hi)).le
    have h₂ (i) : -‖x‖ ≤ D x i := by
      apply (abs_le.mp (show |D x i| ≤ ‖x‖ from ?_)).1
      rw [← Real.norm_eq_abs]
      exact ((D x).norm_coe_le_norm i).trans_eq (D.norm_map x)
    have h₃ : 0 ≤ t + ‖x‖ := by
      obtain ⟨i,hi⟩ := hs
      linarith [h₁ i hi,h₂ i]
    have hx : ‖B (x + ‖x‖ • e)‖ ≤ t + ‖x‖ := by
      apply (hB _ _ h₃).mpr
      intro i hi
      rw [map_add,map_smul,he,ContinuousMap.add_apply,ContinuousMap.smul_apply,
        ContinuousMap.one_apply,smul_eq_mul,abs_le]
      constructor <;> linarith [h₁ i hi,h₂ i]
    have hb : p.val (T (B (x + ‖x‖ • e))) ≤ t + ‖x‖ := by
      apply (le_abs_self _).trans
      rw [← Real.norm_eq_abs]
      exact (p.val.toStrongDual.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (bounded D p.property)).trans
          ((T.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) ht).trans hx)))
    rw [map_add,map_smul,map_add,map_smul,hu,map_add,map_smul,
      smul_eq_mul,normalized D he p.property] at hb
    rw [hR] at ht'
    linarith
  · intro p hp
    apply WeakDual.toStrongDual.injective
    apply ContinuousLinearMap.ext
    intro x
    exact eval_restrict hB (hT (B x)) hp
  intro p q r a b _ _ _ hr
  apply WeakDual.toStrongDual.injective
  apply ContinuousLinearMap.ext
  intro x
  change weakEval x (R r) = weakEval x (a • R p + b • R q)
  rw [map_add,map_smul,map_smul,hR,hR,hR]
  change weakEval (T (B x)) r.val = _
  rw [hr,map_add,map_smul,map_smul]
  rfl

include hB in
theorem retract_iff_lift [CompleteSpace X] (hs : s.Nonempty) {e : X} (he : D e = 1)
    (honto : Function.Surjective B) :
    AffineRetract D (hull D s) ↔
      ∃ T : Y →L[ℝ] X, ‖T‖ ≤ 1 ∧ (∀ y, B (T y) = y) ∧ T (B e) = e := by
  refine ⟨?_,fun ⟨T,ht,hT,hu⟩ => retract_of_lift hB hs he T ht hT hu⟩
  rintro ⟨_,R,hR,hid,ha⟩
  have hm : Nonempty M := ⟨hs.choose⟩
  choose v hv using honto
  have hu' (y : Y) : ∃ u : X, ∀ p : K D, p.val u = R p (v y) := by
    let f : C(K D,ℝ) := ⟨fun p => weakEval (v y) (R p),
      (weakEval (v y)).continuous.comp R.continuous⟩
    have hf : f ∈ A D := by
      intro p q r a b h₁ h₂ h hh
      change weakEval (v y) (R r) = _
      rw [ha p q r a b h₁ h₂ h hh,map_add,map_smul,map_smul]
      rfl
    rw [← kadison D he] at hf
    obtain ⟨u,hu⟩ := hf
    exact ⟨u,fun p => congrArg (fun g : C(K D,ℝ) => g p) hu⟩
  choose u hu using hu'
  have eq (x y : X) (h : ∀ p : K D, p.val x = p.val y) : x = y := by
    apply (embedding D).injective
    exact ContinuousMap.ext h
  let L : Y →ₗ[ℝ] X :=
    { toFun := u
      map_add' := by
        intro y z
        apply eq
        intro p
        rw [map_add,hu,hu,hu,← map_add]
        exact eval_restrict hB (by rw [hv,map_add,hv,hv]) (hR p)
      map_smul' := by
        intro c y
        apply eq
        intro p
        rw [map_smul,hu,hu,← map_smul]
        exact eval_restrict hB (by rw [hv,map_smul,hv]; rfl) (hR p) }
  have hL (y : Y) : ‖L y‖ ≤ 1 * ‖y‖ := by
    rw [one_mul,← image_norm D,ContinuousMap.norm_le _ (norm_nonneg _)]
    intro p
    rw [image_apply,Real.norm_eq_abs]
    change |p.val (u y)| ≤ ‖y‖
    rw [hu,abs_le]
    exact hull_bound D (hR p)
      (fun i hi => abs_le.mp ((hB _ _ (norm_nonneg y)).mp (by rw [hv]) i hi))
  let T := L.mkContinuous 1 hL
  refine ⟨T,T.opNorm_le_bound zero_le_one hL,?_,?_⟩
  · intro y
    apply Eq.trans _ (hv y)
    apply (restrict_eq_iff hB).mpr
    intro i hi
    let p : K D := ⟨point D i,point_mem D i⟩
    change p.val (u y) = p.val (v y)
    rw [hu,hid p (point_hull D hi)]
  apply eq
  intro p
  change p.val (u (B e)) = p.val e
  rw [hu,eval_restrict hB (hv (B e)) (hR p),normalized D he p.property,
    normalized D he (hull_sub D (hR p))]

#print axioms hull_exposed
#print axioms retract_of_lift
#print axioms retract_iff_lift
end Winter.Numerical.States


namespace Winter.Numerical.States
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] (D : X →ₗᵢ[ℝ] C(M,ℝ))

theorem finite_retract {s : Set M} [Fintype s] (hs : s.Nonempty) {e : X} (he : D e = 1)
    (T : (s → ℝ) →L[ℝ] X) (ht : ‖T‖ ≤ 1) (hT : ∀ y, ∀ i : s, D (T y) i = y i)
    (hu : T 1 = e) : AffineRetract D (convexHull ℝ (point D '' s)) := by
  let B := ContinuousLinearMap.pi (fun i : s => (point D i).toStrongDual)
  have hB : Restriction D s B := by
    intro x t ht
    rw [pi_norm_le_iff_of_nonneg ht]
    exact ⟨fun h i hi => by rw [← Real.norm_eq_abs]; exact h ⟨i,hi⟩,
      fun h i => by rw [Real.norm_eq_abs]; exact h i i.property⟩
  have h1 : B e = 1 := by
    ext i
    change D e i = 1
    rw [he,ContinuousMap.one_apply]
  have hh := retract_of_lift hB hs he T ht (fun y => funext (hT y)) (by rwa [h1])
  rwa [hull,((Set.toFinite s).image _).isClosed_convexHull ℝ |>.closure_eq] at hh
#print axioms finite_retract
end Winter.Numerical.States
