import WinterUnital

/-! Preserving the order unit at a cost controlled by Minkowski asymmetry.
The underlying function spaces may have infinitely many coordinates. The
chosen linear maps are only constrained on the indicated domain subspace. -/
noncomputable section
open scoped Classical
open Set AffineExtension
namespace Winter.Minkowski
variable {X Y : Type*} {V : Submodule ℝ (Func X)} {W : Submodule ℝ (Func Y)}
  {T : Set Y} {ι : X → Y} {R : Func X →ₗ[ℝ] Func Y} {c : Func X →ₗ[ℝ] ℝ} {s a : ℝ}

/-- For affine data, this order inequality is the support-function test
for reflection about a center followed by contraction by a factor of s. -/
structure Center (V : Submodule ℝ (Func X)) (c : Func X →ₗ[ℝ] ℝ) (s : ℝ) : Prop where
  one : c 1 = 1
  bound : ∀ u ∈ V, (∀ x, 0 ≤ u x) → ∀ x, u x ≤ (s+1) * c u

structure Section (V : Submodule ℝ (Func X)) (W : Submodule ℝ (Func Y))
    (ι : X → Y) (T : Set Y) (R : Func X →ₗ[ℝ] Func Y) (a : ℝ) : Prop where
  mem : ∀ u ∈ V, R u ∈ W
  restrict : ∀ u ∈ V, ∀ x, R u (ι x) = u x
  bound : ∀ u ∈ V, ∀ r : ℝ, 0 ≤ r → (∀ x, |u x| ≤ r) → ∀ y ∈ T, |R u y| ≤ a * r

def cost (s a : ℝ) := (2*s*a + s - 1)/(s+1)

def adjust (R : Func X →ₗ[ℝ] Func Y) (c : Func X →ₗ[ℝ] ℝ) :=
  R + c.smulRight (1 - R 1)

theorem adjust_apply (u : Func X) :
    adjust R c u = R (u - (c u) • 1) + (c u) • 1 := by
  ext y
  simp [adjust,map_sub,map_smul]
  ring

theorem adjust_one (hc : Center V c s) (R : Func X →ₗ[ℝ] Func Y) : adjust R c 1 = 1 := by
  rw [adjust_apply,hc.one,one_smul,sub_self,map_zero,zero_add,one_smul]

theorem Center.oscillation (hc : Center V c s) (hv : (1 : Func X) ∈ V)
    (hs : 1 ≤ s) {u : Func X} (hu : u ∈ V) {r : ℝ} (hb : ∀ x, |u x| ≤ r) (x : X) :
    |u x - c u| ≤ min (r + |c u|) (s * (r - |c u|)) := by
  refine le_min ((abs_sub _ _).trans (add_le_add_left (hb x) _)) ?_
  have hp := hc.bound _ (V.add_mem (V.smul_mem r hv) hu) (by
    intro z
    change 0 ≤ r * 1 + u z
    linarith [(abs_le.mp (hb z)).1]) x
  have hm := hc.bound _ (V.sub_mem (V.smul_mem r hv) hu) (by
    intro z
    change 0 ≤ r * 1 - u z
    linarith [(abs_le.mp (hb z)).2]) x
  simp only [map_add,map_sub,map_smul,hc.one,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one] at hp hm
  obtain ⟨hl,hh⟩ := abs_le.mp (hb x)
  rcases le_total 0 (c u) with h|h
  · rw [abs_of_nonneg h,abs_le]
    have hr : 0 ≤ r - c u := by
      apply nonneg_of_mul_nonneg_right _ (show 0 < s+1 by linarith)
      linarith
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hs) hr]
  rw [abs_of_nonpos h,abs_le]
  have hr : 0 ≤ r + c u := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < s+1 by linarith)
    linarith
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hs) hr]

theorem cost_bound (ha : 1 ≤ a) (hs : 1 ≤ s) {r d t : ℝ}
    (hd : d ≤ r+t) (ht : d ≤ s*(r-t)) : a*d+t ≤ cost s a * r := by
  have h1 := mul_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hs ha))
    (sub_nonneg.mpr hd)
  have h2 := mul_nonneg (show 0 ≤ 1+a by linarith) (sub_nonneg.mpr ht)
  rw [cost,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < s+1)]
  linarith

theorem Section.adjusted [Nonempty X] (h : Section V W ι T R a)
    (hv : (1 : Func X) ∈ V) (hw : (1 : Func Y) ∈ W) (ha : 1 ≤ a)
    (hc : Center V c s) (hs : 1 ≤ s) :
    Section V W ι T (adjust R c) (cost s a) ∧ adjust R c 1 = 1 := by
  refine ⟨⟨?_,?_,?_⟩,adjust_one hc R⟩
  · intro u hu
    rw [adjust_apply]
    exact W.add_mem (h.mem _ (V.sub_mem hu (V.smul_mem _ hv))) (W.smul_mem _ hw)
  · intro u hu x
    rw [adjust_apply,Pi.add_apply,h.restrict _ (V.sub_mem hu (V.smul_mem _ hv)),Pi.sub_apply,
      Pi.smul_apply,Pi.smul_apply,Pi.one_apply,Pi.one_apply,sub_add_cancel]
  intro u hu r _ hb y hy
  let d := min (r + |c u|) (s * (r - |c u|))
  have hc' := hc.oscillation hv hs hu hb
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hd : 0 ≤ d := (abs_nonneg _).trans (hc' x)
  have e := h.bound _ (V.sub_mem hu (V.smul_mem (c u) hv)) d hd
    (fun z => by
      simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one] using hc' z) y hy
  rw [adjust_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
  exact (abs_add_le _ _).trans ((add_le_add e le_rfl).trans
    (cost_bound ha hs (min_le_left _ _) (min_le_right _ _)))

theorem cost_one (a : ℝ) : cost 1 a = a := by unfold cost; ring

#print axioms Section.adjusted
end Winter.Minkowski
