import NumericalSimultaneous

/-! Finite added scalar constraints give an upper estimate of the
numerical radius by using only the coordinates active at each point. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Winter.Numerical
variable {X Y I : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : X →L[ℝ] Y} {q : I → StrongDual ℝ X}

/-- At a fixed point of the unit ball one small positive step suffices
simultaneously for all scalar constraints, in both signs. -/
theorem active_step (hn : Norming R q) {x y : X} (hx : ‖x‖ ≤ 1)
    {r : ℝ} (hb : ‖R y‖ ≤ r) (ha : ∀ i, |q i x| = 1 → |q i y| ≤ r) :
    ∃ t : ℝ, 0 < t ∧ ∀ a : ℝ, |a| = t → ‖x + a • y‖ ≤ 1 + t*r := by
  obtain ⟨hR,hq⟩ := (hn _ _).mp hx
  have hv : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ t → |q i x| + t * |q i y| ≤ 1 + t*r := by
    rw [eventually_all]
    intro i
    rcases (hq i).eq_or_lt with hi | hi
    · exact Eventually.of_forall fun t ht => add_le_add hi.le (mul_le_mul_of_nonneg_left (ha i hi) ht)
    have hf : ContinuousAt (fun t : ℝ => |q i x| + t * |q i y|) 0 := by fun_prop
    have hg : ContinuousAt (fun t : ℝ => 1 + t*r) 0 := by fun_prop
    exact (hf.eventually_lt hg (by simpa)).mono fun _ h _ => h.le
  obtain ⟨t,ht,hq'⟩ := (eventually_mem_nhdsWithin.and (hv.filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  change 0 < t at ht
  refine ⟨t,ht,?_⟩
  intro a ha'
  apply (hn _ _).mpr
  constructor
  · rw [map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,ha']
    exact add_le_add hR (mul_le_mul_of_nonneg_left hb ht.le)
  intro i
  rw [map_add,map_smul,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,ha']
  exact hq' i ht.le

theorem radius_le_active (hn : Norming R q) {T : X →L[ℝ] X} {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ x, ‖x‖ ≤ 1 → ‖R (T x)‖ ≤ r)
    (ha : ∀ i x, ‖x‖ ≤ 1 → |q i x| = 1 → |q i (T x)| ≤ r) :
    radius T ≤ r := by
  refine Real.sSup_le ?_ hr
  rintro _ ⟨x,f,hx,hf,hfx,rfl⟩
  obtain ⟨t,ht,h⟩ := active_step hn hx.le (hb x hx.le) (fun i => ha i x hx.le)
  have hv (a : ℝ) (ha : |a| = t) : a * f (T x) ≤ t*r := by
    have he := (f.le_opNorm _).trans (show ‖f‖ * ‖x + a • T x‖ ≤ 1 + t*r by
      rw [hf,one_mul]
      exact h a ha)
    rw [Real.norm_eq_abs,map_add,hfx,map_smul,smul_eq_mul] at he
    exact le_of_add_le_add_left ((le_abs_self _).trans he)
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [← abs_of_pos ht,← abs_mul,abs_le,abs_of_pos ht]
  constructor
  · linarith [hv (-t) (by rw [abs_neg,abs_of_pos ht]), abs_of_pos ht]
  exact hv t (abs_of_pos ht)

#print axioms radius_le_active
end Winter.Numerical

