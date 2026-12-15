import NumericalRetraction

/-! The full space of continuous affine functions on the closed
convex hull of evaluations. Its norm is exactly that of boundary
restriction. Every surjective restriction induces an isometric
identification, independently of the existence of linear lifts. -/
noncomputable section
open Set
namespace Winter.Numerical.States
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] (D : X →ₗᵢ[ℝ] C(M,ℝ)) {s : Set M}

instance compactHull (s : Set M) : CompactSpace (hull D s) :=
  isCompact_iff_compactSpace.mp ((compact D).of_isClosed_subset isClosed_closure (hull_sub D))

def faceA (s : Set M) : Submodule ℝ C(hull D s,ℝ) where
  carrier := {f | ∀ p q r : hull D s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    r.val = a • p.val + b • q.val → f r = a * f p + b * f q}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg p q r a b ha hb h he
    simp only [ContinuousMap.add_apply,hf p q r a b ha hb h he,hg p q r a b ha hb h he]
    ring
  smul_mem' := by
    intro c f hf p q r a b ha hb h he
    simp only [ContinuousMap.smul_apply,smul_eq_mul,hf p q r a b ha hb h he]
    ring

def restricted (s : Set M) (x : X) : C(hull D s,ℝ) :=
  ⟨fun p => weakEval x p.val,(weakEval x).continuous.comp continuous_subtype_val⟩

theorem restricted_apply (x : X) (p : hull D s) : restricted D s x p = p.val x := rfl

theorem restricted_affine (x : X) : restricted D s x ∈ faceA D s := by
  intro p q r a b _ _ _ he
  change weakEval x r.val = a * weakEval x p.val + b * weakEval x q.val
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

private def graph (s : Set M) (f : C(hull D s,ℝ)) (δ : ℝ) :=
  range (fun p : hull D s => (p.val,f p + δ))

private theorem graph_compact (f : C(hull D s,ℝ)) (δ : ℝ) : IsCompact (graph D s f δ) :=
  isCompact_range (by fun_prop)

private theorem graph_convex {f : C(hull D s,ℝ)} (hf : f ∈ faceA D s) (δ : ℝ) :
    Convex ℝ (graph D s f δ) := by
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ a b ha hb hab
  let r : hull D s := ⟨a • p.val + b • q.val,((convex_convexHull ℝ (point D '' s)).closure) p.property q.property ha hb hab⟩
  refine ⟨r,Prod.ext rfl ?_⟩
  change f r + δ = a*(f p+δ) + b*(f q+δ)
  rw [hf p q r a b ha hb hab rfl]
  linarith [congrArg (· * δ) hab]

private theorem graph_disjoint (f : C(hull D s,ℝ)) {δ : ℝ} (hd : 0 < δ) :
    Disjoint (graph D s f 0) (graph D s f δ) := by
  apply disjoint_left.mpr
  rintro _ ⟨p,rfl⟩ ⟨q,he⟩
  have hp : q = p := Subtype.ext (congrArg Prod.fst he)
  have hh : f q + δ = f p + 0 := congrArg Prod.snd he
  rw [hp] at hh
  linarith

private theorem split_form (l : StrongDual ℝ (WeakDual ℝ X × ℝ)) :
    ∃ (u : X) (c : ℝ), ∀ p t, l (p,t) = weakEval u p + c*t := by
  obtain ⟨u,hu⟩ := weakEval_surj (l.comp (ContinuousLinearMap.inl ℝ _ _))
  refine ⟨u,l (0,1),fun p t => ?_⟩
  rw [hu,show (p,t) = (p,(0:ℝ)) + t • ((0:WeakDual ℝ X),(1:ℝ)) by simp,map_add,
    map_smul,smul_eq_mul,mul_comm t]
  rfl

theorem approximate_face (hs : s.Nonempty) {e : X} (h1 : D e = 1) {f : C(hull D s,ℝ)} (hf : f ∈ faceA D s)
    {δ : ℝ} (hd : 0 < δ) : ∃ x : X, dist f (restricted D s x) ≤ δ := by
  obtain ⟨l,b,b',hl,hb,hl'⟩ := geometric_hahn_banach_compact_closed
    (graph_convex D hf 0) (graph_compact D f 0) (graph_convex D hf δ)
    (graph_compact D f δ).isClosed (graph_disjoint D f hd)
  obtain ⟨u,c,he⟩ := split_form l
  have hsep (p : hull D s) : p.val u + c*f p < b ∧ b < p.val u + c*(f p + δ) := by
    have h := hl _ (show (p.val,f p + 0) ∈ graph D s f 0 from ⟨p,rfl⟩)
    have h' := hl' _ (show (p.val,f p + δ) ∈ graph D s f δ from ⟨p,rfl⟩)
    rw [he,add_zero] at h
    rw [he] at h'
    exact ⟨h,hb.trans h'⟩
  have hc : 0 < c := by
    obtain ⟨m,hm⟩ := hs
    have hh := hsep ⟨point D m,point_hull D hm⟩
    exact pos_of_mul_pos_left (by linarith : 0 < c*δ) hd.le
  let x := c⁻¹ • (b • e - u)
  refine ⟨x,(ContinuousMap.dist_le hd.le).mpr ?_⟩
  intro p
  have hx : restricted D s x p = (b-p.val u)/c := by
    unfold x
    rw [restricted_apply,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,normalized D h1 (hull_sub D p.property),
      mul_one,div_eq_inv_mul]
  have hh := hsep p
  rw [hx,Real.dist_eq,abs_sub_comm,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hc]
    nlinarith [mul_pos hc hd]
  rw [sub_le_iff_le_add,div_le_iff₀ hc]
  linarith




variable {D} {B : X →L[ℝ] Y} (hB : Restriction D s B)

include hB in
theorem restricted_norm (x : X) : ‖restricted D s x‖ = ‖B x‖ := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro p
    rw [restricted_apply,Real.norm_eq_abs,abs_le]
    exact hull_bound D p.property
      (fun i hi => abs_le.mp ((hB _ _ (norm_nonneg _)).mp le_rfl i hi))
  apply (hB _ _ (norm_nonneg _)).mpr
  intro i hi
  rw [← Real.norm_eq_abs]
  exact (restricted D s x).norm_coe_le_norm ⟨point D i,point_hull D hi⟩

include hB in
theorem hull_equiv [CompleteSpace Y] (hs : s.Nonempty) {e : X} (he : D e = 1)
    (honto : Function.Surjective B) :
    ∃ L : Y ≃ₗᵢ[ℝ] faceA D s, ∀ x : X, (L (B x)).val = restricted D s x := by
  choose v hv using honto
  let J : Y →ₗᵢ[ℝ] faceA D s :=
    { toFun := fun y => ⟨restricted D s (v y),restricted_affine D _⟩
      map_add' := by
        intro y z
        apply Subtype.ext
        apply ContinuousMap.ext
        intro p
        change p.val (v (y+z)) = p.val (v y) + p.val (v z)
        rw [← map_add]
        exact eval_restrict hB (by rw [hv,map_add,hv,hv]) p.property
      map_smul' := by
        intro c y
        apply Subtype.ext
        apply ContinuousMap.ext
        intro p
        change p.val (v (c • y)) = c • p.val (v y)
        rw [← map_smul]
        exact eval_restrict hB (by rw [hv,map_smul,hv]) p.property
      norm_map' := by
        intro y
        change ‖restricted D s (v y)‖ = _
        rw [restricted_norm hB,hv] }
  have hJ (x) : (J (B x)).val = restricted D s x := by
    apply ContinuousMap.ext
    intro p
    exact eval_restrict hB (hv (B x)) p.property
  have h : Function.Surjective J := by
    intro f
    change f ∈ range J
    rw [← J.isometry.isClosedEmbedding.isClosed_range.closure_eq,Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x,hx⟩ := approximate_face D hs he f.property (δ := ε/2) (by positivity)
    refine ⟨_,mem_range_self (f := J) (B x),?_⟩
    change dist f.val (J (B x)).val < _
    rw [hJ]
    exact hx.trans_lt (by linarith)
  exact ⟨LinearIsometryEquiv.ofSurjective J h,hJ⟩

theorem whole_equiv [CompleteSpace X] [Nonempty M] {e : X} (he : D e = 1) :
    ∃ L : X ≃ₗᵢ[ℝ] A D, ∀ x : X, (L x).val = image D x := by
  rw [← kadison D he]
  exact ⟨(embedding D).equivRange,fun _ => rfl⟩

def OnHull {s : Set M} (f : A D) (g : faceA D s) : Prop :=
  ∀ p : hull D s, f.val ⟨p.val,hull_sub D p.property⟩ = g.val p

include hB in
theorem models [CompleteSpace X] [CompleteSpace Y] (hs : s.Nonempty) {e : X} (he : D e = 1)
    (honto : Function.Surjective B) :
    ∃ (L : X ≃ₗᵢ[ℝ] A D) (J : Y ≃ₗᵢ[ℝ] faceA D s),
      ∀ x y, OnHull (L x) (J y) ↔ B x = y := by
  have hm : Nonempty M := ⟨hs.choose⟩
  obtain ⟨L,hL⟩ := whole_equiv he
  obtain ⟨J,hJ⟩ := hull_equiv hB hs he honto
  refine ⟨L,J,?_⟩
  intro x y
  constructor
  · intro h
    apply J.injective
    apply Subtype.ext
    rw [hJ]
    apply ContinuousMap.ext
    intro p
    have hp := h p
    rw [hL] at hp
    exact hp
  rintro rfl
  intro p
  rw [hL,hJ]
  rfl


def LinearLift (D : X →ₗᵢ[ℝ] C(M,ℝ)) (s : Set M) (k : ℝ) : Prop :=
  ∃ T : faceA D s →L[ℝ] A D, ‖T‖ ≤ k ∧ ∀ f, OnHull (T f) f

def IndividualLift (D : X →ₗᵢ[ℝ] C(M,ℝ)) (s : Set M) (k : ℝ) : Prop :=
  ∀ f : faceA D s, ‖f‖ ≤ 1 → ∃ g : A D, ‖g‖ ≤ k ∧ OnHull g f

theorem LinearLift.individual {k : ℝ} (h : LinearLift D s k) : IndividualLift D s k := by
  obtain ⟨T,ht,hT⟩ := h
  intro f hf
  exact ⟨T f,(T.le_opNorm f).trans ((mul_le_of_le_one_right (norm_nonneg _) hf).trans ht),hT f⟩

include hB in
theorem linear_iff [CompleteSpace X] [CompleteSpace Y] (hs : s.Nonempty) {e : X} (he : D e = 1)
    (honto : Function.Surjective B) (k : ℝ) :
    LinearLift D s k ↔ ∃ T : Y →L[ℝ] X, ‖T‖ ≤ k ∧ ∀ y, B (T y) = y := by
  obtain ⟨L,J,h⟩ := models hB hs he honto
  constructor
  · rintro ⟨T,ht,hT⟩
    let S := L.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.comp J.toContinuousLinearEquiv.toContinuousLinearMap)
    refine ⟨S,?_,?_⟩
    · apply S.opNorm_le_bound ((norm_nonneg T).trans ht)
      intro y
      change ‖L.symm (T (J y))‖ ≤ _
      rw [L.symm.norm_map]
      exact (T.le_opNorm _).trans (by rw [J.norm_map]; exact mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    intro y
    apply (h _ _).mp
    change OnHull (L (L.symm (T (J y)))) _
    rw [L.apply_symm_apply]
    exact hT _
  rintro ⟨T,ht,hT⟩
  let S := L.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp J.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨S,?_,?_⟩
  · apply S.opNorm_le_bound ((norm_nonneg T).trans ht)
    intro f
    change ‖L (T (J.symm f))‖ ≤ _
    rw [L.norm_map]
    exact (T.le_opNorm _).trans (by rw [J.symm.norm_map]; exact mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  intro f
  change OnHull (L (T (J.symm f))) _
  have hh := (h _ _).mpr (hT (J.symm f))
  rwa [J.apply_symm_apply] at hh

#print axioms hull_equiv
#print axioms models
#print axioms linear_iff
end Winter.Numerical.States
