import NumericalStates
/-!
Representation of the Banach function system by all continuous affine
functions on its genuine weak-star state space. Separation of two
vertical translates of a compact graph proves uniform approximation.
The isometric image is closed by completeness.
-/
noncomputable section
open Set
namespace Winter.Numerical.States
set_option backward.isDefEq.respectTransparency false
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] (D : X →ₗᵢ[ℝ] C(M,ℝ))

instance compactK : CompactSpace (K D) := isCompact_iff_compactSpace.mp (compact D)

/-- The subspace of all continuous affine functions on the compact
convex set K, in the supremum norm. -/
def A : Submodule ℝ C(K D,ℝ) where
  carrier := {f | ∀ p q r : K D, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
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

def image (x : X) : C(K D,ℝ) :=
  ⟨fun p => weakEval x p.val,(weakEval x).continuous.comp continuous_subtype_val⟩

theorem image_apply (x : X) (p : K D) : image D x p = p.val x := rfl

theorem image_affine (x : X) : image D x ∈ A D := by
  intro p q r a b _ _ _ he
  change weakEval x r.val = a * weakEval x p.val + b * weakEval x q.val
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem image_norm (x : X) : ‖image D x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro p
    exact (p.val.toStrongDual.le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg _) (bounded D p.property))
  rw [← D.norm_map x,ContinuousMap.norm_le _ (norm_nonneg _)]
  intro p
  exact (image D x).norm_coe_le_norm ⟨point D p,point_mem D p⟩

def embedding : X →ₗᵢ[ℝ] C(K D,ℝ) where
  toFun := image D
  map_add' := by intro x y; ext p; exact map_add p.val x y
  map_smul' := by intro c x; ext p; exact map_smul p.val c x
  norm_map' := image_norm D

private def graph (f : C(K D,ℝ)) (δ : ℝ) :=
  range (fun p : K D => (p.val,f p + δ))

private theorem graph_compact (f : C(K D,ℝ)) (δ : ℝ) : IsCompact (graph D f δ) :=
  isCompact_range (by fun_prop)

private theorem graph_convex {f : C(K D,ℝ)} (hf : f ∈ A D) (δ : ℝ) :
    Convex ℝ (graph D f δ) := by
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ a b ha hb hab
  let r : K D := ⟨a • p.val + b • q.val,(convex D) p.property q.property ha hb hab⟩
  refine ⟨r,Prod.ext rfl ?_⟩
  change f r + δ = a*(f p+δ) + b*(f q+δ)
  rw [hf p q r a b ha hb hab rfl]
  linarith [congrArg (· * δ) hab]

private theorem graph_disjoint (f : C(K D,ℝ)) {δ : ℝ} (hd : 0 < δ) :
    Disjoint (graph D f 0) (graph D f δ) := by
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

theorem approximate [Nonempty M] {e : X} (h1 : D e = 1) {f : C(K D,ℝ)} (hf : f ∈ A D)
    {δ : ℝ} (hd : 0 < δ) : ∃ x : X, dist f (image D x) ≤ δ := by
  obtain ⟨l,b,b',hl,hb,hl'⟩ := geometric_hahn_banach_compact_closed
    (graph_convex D hf 0) (graph_compact D f 0) (graph_convex D hf δ)
    (graph_compact D f δ).isClosed (graph_disjoint D f hd)
  obtain ⟨u,c,he⟩ := split_form l
  have hsep (p : K D) : p.val u + c*f p < b ∧ b < p.val u + c*(f p + δ) := by
    have h := hl _ (show (p.val,f p + 0) ∈ graph D f 0 from ⟨p,rfl⟩)
    have h' := hl' _ (show (p.val,f p + δ) ∈ graph D f δ from ⟨p,rfl⟩)
    rw [he,add_zero] at h
    rw [he] at h'
    exact ⟨h,hb.trans h'⟩
  have hc : 0 < c := by
    obtain ⟨m⟩ := ‹Nonempty M›
    have hh := hsep ⟨point D m,point_mem D m⟩
    exact pos_of_mul_pos_left (by linarith : 0 < c*δ) hd.le
  let x := c⁻¹ • (b • e - u)
  refine ⟨x,(ContinuousMap.dist_le hd.le).mpr ?_⟩
  intro p
  have hx : image D x p = (b-p.val u)/c := by
    unfold x
    rw [image_apply,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,normalized D h1 p.property,
      mul_one,div_eq_inv_mul]
  have hh := hsep p
  rw [hx,Real.dist_eq,abs_sub_comm,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hc]
    nlinarith [mul_pos hc hd]
  rw [sub_le_iff_le_add,div_le_iff₀ hc]
  linarith

theorem kadison [Nonempty M] [CompleteSpace X] {e : X} (h1 : D e = 1) :
    (embedding D).range = A D := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact image_affine D x
  intro f hf
  have hcl := (embedding D).isometry.isClosedEmbedding.isClosed_range
  change f ∈ Set.range (embedding D)
  rw [← hcl.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x,hx⟩ := approximate D h1 hf (δ := ε/2) (by positivity)
  exact ⟨_,⟨x,rfl⟩,hx.trans_lt (by linarith)⟩

theorem numerical_index [Nonempty M] [Nontrivial X] [CompleteSpace X] {e : X}
    (h1 : D e = 1) : index (A D) = index X := by
  rw [← kadison D h1]
  exact index_equiv (embedding D).equivRange

#print axioms approximate
#print axioms kadison
#print axioms numerical_index
end Winter.Numerical.States
