import WinterMinkowskiHull

/-! The entire cost curve when the image of the order unit may deviate from
one by a prescribed amount. The same reflected pair is sharp throughout. -/
noncomputable section
open scoped Classical
open Set AffineExtension
namespace Winter.Minkowski
variable {X Y : Type*} {V : Submodule ℝ (Func X)} {W : Submodule ℝ (Func Y)}
  {T : Set Y} {ι : X → Y} {R : Func X →ₗ[ℝ] Func Y} {c : Func X →ₗ[ℝ] ℝ} {s a δ : ℝ}

def Deviation (T : Set Y) (R : Func X →ₗ[ℝ] Func Y) (δ : ℝ) : Prop :=
  ∀ y ∈ T, |R 1 y - 1| ≤ δ

def rate (s : ℝ) : ℝ := (s-1)/(s+1)
def profile (s a δ : ℝ) : ℝ := a + rate s * max 0 (a + 1 - δ)

theorem profile_zero (hs : 1 ≤ s) (ha : 1 ≤ a) : profile s a 0 = cost s a := by
  rw [profile,sub_zero,max_eq_right (by linarith : 0 ≤ a+1),rate,cost]
  have hp : 0 < s+1 := by linarith
  field_simp
  ring

theorem profile_end (h : a+1 ≤ δ) : profile s a δ = a := by
  rw [profile,max_eq_left (sub_nonpos.mpr h),mul_zero,add_zero]

theorem Section.deviation (h : Section V W ι T R a) (hv : (1 : Func X) ∈ V) :
    Deviation T R (a+1) := by
  intro y hy
  have hh := h.bound _ hv 1 zero_le_one (by simp) y hy
  rw [mul_one] at hh
  exact (abs_sub _ _).trans (add_le_add hh abs_one.le)

private theorem blend_bound (hs : 1 ≤ s) (ha : 1 ≤ a) :
    let t := max 0 (a+1-δ)/(a+1)
    (1-t)*a + t*cost s a = profile s a δ := by
  have hp : 0 < a+1 := by linarith
  have he : cost s a = a + rate s * (a+1) := by
    rw [← profile_zero hs ha,profile,sub_zero,max_eq_right hp.le]
  rw [he,profile]
  dsimp
  field_simp
  ring

theorem Section.approximate [Nonempty X] (h : Section V W ι T R a)
    (hv : (1 : Func X) ∈ V) (hw : (1 : Func Y) ∈ W) (ha : 1 ≤ a)
    (hc : Center V c s) (hs : 1 ≤ s) (hd : 0 ≤ δ) :
    ∃ Q, Section V W ι T Q (profile s a δ) ∧ Deviation T Q δ := by
  let t := max 0 (a+1-δ)/(a+1)
  have hp : 0 < a+1 := by linarith
  have ht : 0 ≤ t := div_nonneg (le_max_left _ _) hp.le
  have hu : t ≤ 1 := (div_le_one hp).mpr (max_le hp.le (sub_le_self _ hd))
  have ht' := sub_nonneg.mpr hu
  let Q := (1-t) • R + t • adjust R c
  obtain ⟨hb,h1⟩ := h.adjusted hv hw ha hc hs
  have e (u) (y) : Q u y = (1-t)*R u y + t*adjust R c u y := rfl
  refine ⟨Q,⟨?_,?_,?_⟩,?_⟩
  · intro u hV
    exact W.add_mem (W.smul_mem _ (h.mem _ hV)) (W.smul_mem _ (hb.mem _ hV))
  · intro u hV x
    rw [e,h.restrict _ hV,hb.restrict _ hV]
    ring
  · intro u hV r hr hu y hy
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ht',abs_of_nonneg ht]
    refine (add_le_add (mul_le_mul_of_nonneg_left (h.bound u hV r hr hu y hy) ht')
      (mul_le_mul_of_nonneg_left (hb.bound u hV r hr hu y hy) ht)).trans ?_
    rw [← mul_assoc,← mul_assoc,← add_mul]
    exact le_of_eq (congrArg (· * r) (blend_bound (δ := δ) hs ha))
  intro y hy
  rw [e,h1,Pi.one_apply,show (1-t)*R 1 y + t*1 - 1 = (1-t)*(R 1 y-1) by ring,
    abs_mul,abs_of_nonneg ht']
  refine (mul_le_mul_of_nonneg_left (h.deviation hv y hy) ht').trans ?_
  have he : t*(a+1) = max 0 (a+1-δ) := div_mul_cancel₀ _ hp.ne'
  linarith [le_max_right 0 (a+1-δ)]

private theorem profile_arith (hs : 1 ≤ s) (hd : δ < a+1)
    {m t v : ℝ} (hm : 0 ≤ m) (ht : a+1-δ ≤ t)
    (h : m*(t-a)-2*(t*v-a*m) ≤ profile s a δ * m) : m ≤ (s+1)*v := by
  have hr : 0 ≤ rate s := div_nonneg (sub_nonneg.mpr hs) (by linarith)
  have hp := sub_pos.mpr hd
  rw [profile,max_eq_right hp.le] at h
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hr) hm
  have eq : m-2*v ≤ rate s*m := by
    apply le_of_mul_le_mul_left _ (hp.trans_le ht)
    linarith
  rw [rate,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < s+1)] at eq
  linarith

theorem recover_approximate {Q : Func X →ₗ[ℝ] Func (Bool × X)}
    (h : Section V (double V a) bottom univ Q (profile s a δ))
    (hδ : Deviation univ Q δ) (hv : (1 : Func X) ∈ V)
    (ht : Attains V) (hs : 1 ≤ s) (hd : δ < a+1) (p : X) :
    ∃ C, Center V C s := by
  let t := Q 1 (true,p) + a
  have hle : a+1-δ ≤ t := by
    unfold t
    linarith [(abs_le.mp (hδ (true,p) trivial)).1]
  have hp := (sub_pos.mpr hd).trans_le hle
  let B := ((LinearMap.proj (φ := fun _ : Bool × X => ℝ) (true,p)).comp Q) +
    a • LinearMap.proj (φ := fun _ : X => ℝ) p
  let C := t⁻¹ • B
  have e (u) (hu : u ∈ V) (x : X) : Q u (true,x) = t * C u - a * u x := by
    obtain ⟨_,b,hb⟩ := h.mem _ hu
    have eq (y) : Q u (true,y) = b-a*u y := by
      rw [hb,show Q u (false,y) = u y from h.restrict _ hu _]
    change Q u (true,x) = t * (t⁻¹ * (Q u (true,p) + a*u p)) - a*u x
    rw [mul_inv_cancel_left₀ hp.ne',eq,eq,sub_add_cancel]
  have eo : C 1 = 1 := by
    change t⁻¹ * (Q 1 (true,p)+a*1) = 1
    rw [mul_one]
    exact inv_mul_cancel₀ hp.ne'
  refine ⟨C,eo,?_⟩
  intro u hu hn z
  obtain ⟨x,hx⟩ := ht _ hu
  have hw := V.sub_mem (V.smul_mem (u x) hv) (V.smul_mem (2:ℝ) hu)
  have hb (y) : |((u x) • 1 - (2:ℝ) • u) y| ≤ u x := by
    change |u x * 1 - 2*u y| ≤ u x
    rw [abs_le]
    constructor <;> linarith [hn y,hx y]
  have hh := (abs_le.mp (h.bound _ hw (u x) (hn x) hb (true,x) trivial)).2
  rw [map_sub,map_smul,map_smul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,e 1 hv,e u hu,eo,Pi.one_apply,mul_one,mul_one] at hh
  exact (hx z).trans (profile_arith hs hd (hn x) hle hh)

theorem profile_sharp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hk : Convex ℝ K) (hf : IsCompact K) (hn : K.Nonempty)
    (hs : 1 ≤ s) (ha : 1 ≤ a) (hδ : 0 ≤ δ) (hd : δ < a+1) :
    (∃ R, Section (onBody K) (double (onBody K) a) bottom univ R (profile s a δ) ∧
      Deviation univ R δ) ↔ ∃ c, GeometricCenter K c s := by
  let _ : Nonempty K := hn.to_subtype
  constructor
  · rintro ⟨R,h,hR⟩
    obtain ⟨p⟩ := (inferInstance : Nonempty K)
    obtain ⟨C,hC⟩ := recover_approximate h hR (body_one K) (compact_attains hf hn) hs hd p
    exact to_point hk hf.isClosed hn hC hs
  rintro ⟨c,hc⟩
  exact (reflection (onBody K) ha).approximate (body_one K) (double_one (body_one K) a) ha
    (to_functional hc hs) hs hδ

theorem large_deviation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {b : ℝ}
    (hf : IsCompact K) (hn : K.Nontrivial) (ha : 1 ≤ a) (hd : a+1 ≤ δ) :
    (∃ R, Section (onBody K) (double (onBody K) a) bottom univ R b ∧
      Deviation univ R δ) ↔ a ≤ b := by
  refine ⟨fun ⟨R,h,_⟩ => (unrestricted hf hn ha).mp ⟨R,h⟩,?_⟩
  intro h
  have hh := reflection (onBody K) ha
  exact ⟨_,⟨hh.mem,hh.restrict,fun v hv r hr hvr z hz =>
    (hh.bound v hv r hr hvr z hz).trans (mul_le_mul_of_nonneg_right h hr)⟩,
    fun y hy => (hh.deviation (body_one K) y hy).trans hd⟩

#print axioms Section.approximate
#print axioms profile_sharp
#print axioms large_deviation
end Winter.Minkowski
