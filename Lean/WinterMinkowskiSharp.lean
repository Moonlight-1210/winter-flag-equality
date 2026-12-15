import WinterMinkowskiLift

/-! Sharpness on a reflected and dilated second copy. A unital section on
this pair recovers a center satisfying exactly the input asymmetry bound. -/
noncomputable section
open scoped Classical
open Set AffineExtension
namespace Winter.Minkowski
variable {X : Type*} {V : Submodule ℝ (Func X)} {s a b : ℝ}

def bottom (x : X) : Bool × X := (false,x)

def double (V : Submodule ℝ (Func X)) (a : ℝ) : Submodule ℝ (Func (Bool × X)) where
  carrier := {g | (g ∘ bottom) ∈ V ∧ ∃ t : ℝ, ∀ x, g (true,x) = t - a * g (false,x)}
  zero_mem' := ⟨V.zero_mem,0,by simp⟩
  add_mem' := by
    rintro f g ⟨hf,r,hf'⟩ ⟨hg,t,hg'⟩
    refine ⟨V.add_mem hf hg,r+t,?_⟩
    intro x
    simp only [Pi.add_apply,hf',hg']
    ring
  smul_mem' := by
    rintro k f ⟨hf,r,hf'⟩
    refine ⟨V.smul_mem k hf,k*r,?_⟩
    intro x
    simp only [Pi.smul_apply,hf',smul_eq_mul]
    ring

theorem double_one (hv : (1 : Func X) ∈ V) (a : ℝ) :
    (1 : Func (Bool × X)) ∈ double V a :=
  ⟨hv,1+a,fun x => by simp⟩

def reflect (a : ℝ) : Func X →ₗ[ℝ] Func (Bool × X) where
  toFun u z := if z.1 then -a * u z.2 else u z.2
  map_add' := by
    intro u v
    ext ⟨j,x⟩
    cases j <;> simp [mul_add]
  map_smul' := by
    intro k u
    ext ⟨j,x⟩
    cases j <;> simp
    ring

theorem reflection (V : Submodule ℝ (Func X)) (ha : 1 ≤ a) :
    Section V (double V a) bottom univ (reflect a) a := by
  refine ⟨fun u hu => ⟨hu,0,fun x => by simp [reflect]⟩,fun _ _ _ => rfl,?_⟩
  rintro u _ r hr hb ⟨j,x⟩ _
  cases j
  · exact (hb x).trans (le_mul_of_one_le_left hr ha)
  change |-a*u x| ≤ a*r
  have ha' : 0 ≤ a := by linarith
  rw [abs_mul,abs_neg,abs_of_nonneg ha']
  exact mul_le_mul_of_nonneg_left (hb _) ha'

theorem lower {R : Func X →ₗ[ℝ] Func (Bool × X)}
    (h : Section V (double V a) bottom univ R b)
    {u : Func X} (hu : u ∈ V) (hb : ∀ x, |u x| ≤ 1) {x y : X}
    (hx : u x = 1) (hy : u y = -1) : a ≤ b := by
  obtain ⟨_,t,e⟩ := h.mem _ hu
  have ex : R u (true,x) = t - a := by
    rw [e,show R u (false,x) = u x from h.restrict _ hu _,hx,mul_one]
  have ey : R u (true,y) = t + a := by
    rw [e,show R u (false,y) = u y from h.restrict _ hu _,hy]
    ring
  have hh := h.bound _ hu 1 zero_le_one hb
  linarith [(abs_le.mp (hh (true,x) trivial)).1,(abs_le.mp (hh (true,y) trivial)).2]

def recover (a : ℝ) (R : Func X →ₗ[ℝ] Func (Bool × X)) (p : X) : Func X →ₗ[ℝ] ℝ :=
  (1+a)⁻¹ • (((LinearMap.proj (φ := fun _ : Bool × X => ℝ) (true,p)).comp R) +
    a • LinearMap.proj (φ := fun _ : X => ℝ) p)

theorem recover_eq {R : Func X →ₗ[ℝ] Func (Bool × X)}
    (h : Section V (double V a) bottom univ R b) (ha : 1 ≤ a) (p : X)
    {u : Func X} (hu : u ∈ V) (x : X) :
    R u (true,x) = (1+a)*recover a R p u - a*u x := by
  obtain ⟨_,t,e⟩ := h.mem _ hu
  have ee (z) : R u (true,z) = t-a*u z := by
    rw [e,show R u (false,z) = u z from h.restrict _ hu _]
  change R u (true,x) = (1+a) * ((1+a)⁻¹ * (R u (true,p) + a*u p)) - a*u x
  rw [mul_inv_cancel_left₀ (by linarith : 1+a ≠ 0),ee,ee,sub_add_cancel]

def Attains (V : Submodule ℝ (Func X)) : Prop :=
  ∀ u ∈ V, ∃ x, ∀ y, u y ≤ u x

theorem finite_attains [Fintype X] [Nonempty X] (V : Submodule ℝ (Func X)) : Attains V := by
  intro u _
  obtain ⟨x,_,hx⟩ := Finset.univ.exists_max_image u Finset.univ_nonempty
  exact ⟨x,fun y => hx y (Finset.mem_univ _)⟩

private theorem arith {m t : ℝ} (ha : 1 ≤ a) (hs : 1 ≤ s)
    (h : m - 2*((1+a)*t-a*m) ≤ cost s a * m) : m ≤ (s+1)*t := by
  rw [cost,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < s+1)] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1+a) by linarith)
  linarith

theorem recover_center {R : Func X →ₗ[ℝ] Func (Bool × X)}
    (h : Section V (double V a) bottom univ R (cost s a)) (h1 : R 1 = 1)
    (hv : (1 : Func X) ∈ V) (ht : Attains V) (ha : 1 ≤ a) (hs : 1 ≤ s) (p : X) :
    Center V (recover a R p) s := by
  constructor
  · change (1+a)⁻¹ * (R 1 (true,p)+a*1) = 1
    rw [h1,Pi.one_apply,mul_one,inv_mul_cancel₀ (by linarith : 1+a ≠ 0)]
  intro u hu hp z
  obtain ⟨x,hx⟩ := ht _ hu
  have hw := V.sub_mem (V.smul_mem (u x) hv) (V.smul_mem (2:ℝ) hu)
  have hb (y) : |((u x) • 1 - (2:ℝ) • u) y| ≤ u x := by
    change |u x * 1 - 2*u y| ≤ u x
    rw [abs_le]
    constructor <;> linarith [hp y,hx y]
  have hh := (abs_le.mp (h.bound _ hw (u x) (hp x) hb (true,x) trivial)).2
  rw [map_sub,map_smul,map_smul,h1,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,Pi.one_apply,
    smul_eq_mul,smul_eq_mul,mul_one,recover_eq h ha p hu] at hh
  exact (hx z).trans (arith ha hs hh)

theorem sharp [Nonempty X] (hv : (1 : Func X) ∈ V) (ht : Attains V)
    (ha : 1 ≤ a) (hs : 1 ≤ s) :
    (∃ R, Section V (double V a) bottom univ R (cost s a) ∧ R 1 = 1) ↔
      ∃ c, Center V c s := by
  constructor
  · rintro ⟨R,h,h1⟩
    obtain ⟨p⟩ := (inferInstance : Nonempty X)
    exact ⟨_,recover_center h h1 hv ht ha hs p⟩
  rintro ⟨c,hc⟩
  exact ⟨_,(reflection V ha).adjusted hv (double_one hv a) ha hc hs⟩

#print axioms lower
#print axioms recover_center
#print axioms sharp
end Winter.Minkowski
