import WinterMinkowskiSharp

/-! The center condition on affine functions is equivalent to inclusion of
the reflected and contracted body. The doubled system consists exactly of
the affine values on the two parallel copies. -/
noncomputable section
open scoped Classical
open Set Module AffineExtension
namespace Winter.Minkowski
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {s a : ℝ}

def onBody (K : Set E) : Submodule ℝ (Func K) where
  carrier := {u | ∃ l : E →ₗ[ℝ] ℝ, ∃ b : ℝ, ∀ x : K, u x = l x + b}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro f g ⟨l,b,e⟩ ⟨l',b',e'⟩
    exact ⟨l+l',b+b',fun x => by simp [e,e']; ring⟩
  smul_mem' := by
    rintro t u ⟨l,b,e⟩
    exact ⟨t • l,t*b,fun x => by simp [e,mul_add]⟩

theorem body_one (K : Set E) : (1 : Func K) ∈ onBody K := ⟨0,1,by simp⟩

def GeometricCenter (K : Set E) (c : E) (s : ℝ) : Prop :=
  c ∈ K ∧ ∀ x ∈ K, s⁻¹ • ((s+1) • c - x) ∈ K

theorem to_functional {c : E} (hc : GeometricCenter K c s) (hs : 1 ≤ s) :
    Center (onBody K) (LinearMap.proj (φ := fun _ : K => ℝ) ⟨c,hc.1⟩) s := by
  refine ⟨rfl,?_⟩
  rintro u ⟨l,b,e⟩ hu x
  have h := hu ⟨_,hc.2 x x.property⟩
  rw [e] at h
  change 0 ≤ l (s⁻¹ • ((s+1) • c - x.val)) + b at h
  rw [map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul] at h
  have hp : 0 < s := by linarith
  have h' := mul_nonneg hp.le h
  rw [mul_add,mul_inv_cancel_left₀ hp.ne'] at h'
  rw [LinearMap.proj_apply,e,e]
  change l x + b ≤ (s+1) * (l c + b)
  linarith

variable [FiniteDimensional ℝ E]

theorem to_point (hk : Convex ℝ K) (hf : IsClosed K) (hn : K.Nonempty)
    {C : Func K →ₗ[ℝ] ℝ} (hc : Center (onBody K) C s) (hs : 1 ≤ s) :
    ∃ c : E, GeometricCenter K c s := by
  let j : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] Func K := LinearMap.pi fun x : K => Module.Dual.eval ℝ E x
  let c := (Module.evalEquiv ℝ E).symm (C.comp j)
  have e (l : E →ₗ[ℝ] ℝ) : C (j l) = l c :=
    (Module.apply_evalEquiv_symm_apply ℝ E l (C.comp j)).symm
  have h (l : E →ₗ[ℝ] ℝ) (b : ℝ) (hb : ∀ x ∈ K, b < l x) (x : K) :
      l x - b ≤ (s+1) * (l c - b) := by
    have ju : j l - b • 1 ∈ onBody K :=
      ⟨l,-b,fun z => by change l z - b*1 = l z + -b; ring⟩
    have hu (z : K) : 0 ≤ (j l - b • 1) z := by
      change 0 ≤ l z - b*1
      linarith [hb _ z.property]
    have hh := hc.bound _ ju hu x
    rw [map_sub,map_smul,hc.one,smul_eq_mul,mul_one,e] at hh
    change l x - b*1 ≤ _ at hh
    rwa [mul_one] at hh
  refine ⟨c,?_,?_⟩
  · by_contra hno
    obtain ⟨l,b,hl,hb⟩ := geometric_hahn_banach_point_closed hk hf hno
    obtain ⟨x,hx⟩ := hn
    have h' : l x - b ≤ (s+1) * (l c - b) := h l.toLinearMap b hb ⟨x,hx⟩
    exact (not_lt_of_ge h') ((mul_neg_of_pos_of_neg (by linarith : 0 < s+1)
      (sub_neg.mpr hl)).trans (sub_pos.mpr (hb _ hx)))
  intro x hx
  by_contra hno
  obtain ⟨l,b,hl,hb⟩ := geometric_hahn_banach_point_closed hk hf hno
  have h' : l x - b ≤ (s+1) * (l c - b) := h l.toLinearMap b hb ⟨x,hx⟩
  rw [map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul] at hl
  have hp : 0 < s := by linarith
  have he := mul_lt_mul_of_pos_left hl hp
  rw [mul_inv_cancel_left₀ hp.ne'] at he
  linarith

theorem compact_attains (hk : IsCompact K) (hn : K.Nonempty) : Attains (onBody K) := by
  rintro u ⟨l,b,e⟩
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn hn (l.continuous_of_finiteDimensional.continuousOn)
  refine ⟨⟨x,hx⟩,?_⟩
  intro y
  rw [e,e]
  exact add_le_add_left (hm y.property) _

theorem geometric_sharp (hk : Convex ℝ K) (hf : IsCompact K) (hn : K.Nonempty)
    (hs : 1 ≤ s) (ha : 1 ≤ a) :
    (∃ R, Section (onBody K) (double (onBody K) a) bottom univ R (cost s a) ∧ R 1 = 1) ↔
      ∃ c, GeometricCenter K c s := by
  let _ : Nonempty K := hn.to_subtype
  rw [sharp (body_one K) (compact_attains hf hn) ha hs]
  exact ⟨fun ⟨_,hc⟩ => to_point hk hf.isClosed hn hc hs,fun ⟨_,hc⟩ => ⟨_,to_functional hc hs⟩⟩

omit [FiniteDimensional ℝ E] in
def layer (a : ℝ) (z : Bool × K) : ℝ × E :=
  if z.1 then (1,(-a) • z.2.val) else (0,z.2.val)

omit [FiniteDimensional ℝ E] in
theorem layer_values {g : Func (Bool × K)} :
    g ∈ double (onBody K) a ↔
      ∃ f ∈ affineSpace (ℝ × E), ∀ z, g z = f (layer a z) := by
  constructor
  · rintro ⟨⟨l,b,e⟩,t,ht⟩
    let k : ℝ × E →ₗ[ℝ] ℝ := l.comp (LinearMap.snd ℝ ℝ E) +
      (t-(1+a)*b) • LinearMap.fst ℝ ℝ E
    refine ⟨fun z => k z + b,⟨k,b,fun _ => rfl⟩,?_⟩
    have ee (x : K) : g (false,x) = l x + b := e x
    rintro ⟨j,x⟩
    cases j <;> simp [k,layer,ht,ee]
    ring
  rintro ⟨f,⟨l,b,e⟩,hf⟩
  let k := l.comp (LinearMap.inr ℝ ℝ E)
  refine ⟨⟨k,b,fun x => (hf (false,x)).trans (e _)⟩,l (1,0)+(1+a)*b,?_⟩
  intro x
  have eq : layer a (true,x) = (1,0) + (-a) • layer a (false,x) := by
    ext <;> simp [layer]
  rw [hf,hf,e,e,eq,map_add,map_smul,smul_eq_mul]
  ring

#print axioms geometric_sharp
#print axioms layer_values
end Winter.Minkowski
