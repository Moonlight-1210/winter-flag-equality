import NumericalTwoRows
import NumericalMeanPath

/-!
Thirty-two intervals and two isolated points. An arbitrarily small
strict perturbation is obtained by continuity at a non-strict graph.
-/
noncomputable section
open Set MeasureTheory WithLp Filter
open scoped Topology
namespace Winter.Numerical.TwoRows
set_option backward.isDefEq.respectTransparency false

abbrev U := (volume : Measure unitInterval)
abbrev Y := Fourth.Y (Fin 2)
abbrev J := Bool × Bool × Bool × Bool × Fin 2

def D : Y × Y →ₗᵢ[ℝ] (J → ℝ) :=
  pairEmbed (diamondEmbed (diamondEmbed (diamondEmbed
    (LinearIsometry.id : (Fin 2 → ℝ) →ₗᵢ[ℝ] (Fin 2 → ℝ)))))

abbrev q := Fourth.q rows
abbrev shift := Fourth.shift rows other B

def weight (i : Fin 2) : StrongDual ℝ Y :=
  { toFun := fun x => x.snd.snd.snd i
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; rfl
    cont := by fun_prop }

def start (i : Fin 2) : StrongDual ℝ (Y × Y) :=
  (weight i).comp (ContinuousLinearMap.fst ℝ Y Y)

def first (i : Fin 2) : StrongDual ℝ (Y × Y) :=
  (q i).comp (ContinuousLinearMap.fst ℝ Y Y)

def difference (i : Fin 2) : StrongDual ℝ (Y × Y) :=
  start i - (weight i).comp (ContinuousLinearMap.snd ℝ Y Y)

def adjust (δ : ℝ) (i : Fin 2) : StrongDual ℝ (Y × Y) :=
  first i + δ • difference i

abbrev Example (δ : ℝ) := MeanGraph U D (adjust δ)

theorem adjust_apply (δ : ℝ) (i : Fin 2) (y : Y × Y) :
    adjust δ i y = q i y.1 + δ * (weight i y.1 - weight i y.2) := rfl

theorem adjust_zero (i : Fin 2) (y : Y × Y) : adjust 0 i y = q i y.1 := by
  rw [adjust_apply,zero_mul,add_zero]

theorem weight_le (i : Fin 2) (y : Y) : |weight i y| ≤ ‖y‖ := by
  change |y.snd.snd.snd i| ≤ ‖Fourth.pt y.fst y.snd.fst y.snd.snd.fst y.snd.snd.snd‖
  rw [Fourth.norm_pt,← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans (le_add_of_nonneg_left (by positivity))

def core (v : Fin 2 → ℝ) : Y := Fourth.pt 0 0 0 v

theorem q_core (i : Fin 2) (v : Fin 2 → ℝ) : q i (core v) = v i := by
  simp [q,core,Fourth.q_pt]

theorem weight_core (i : Fin 2) (v : Fin 2 → ℝ) : weight i (core v) = v i := rfl

theorem core_norm (v : Fin 2 → ℝ) : ‖core v‖ = ‖v‖ := by simp [core,Fourth.norm_pt]

theorem D_pair (v w : Fin 2 → ℝ) (j : J) :
    D (core v,core w) j = if j.1 then v j.2.2.2.2 else w j.2.2.2.2 := by
  rcases j with ⟨u,d,b,c,i⟩
  cases u <;> cases d <;> cases b <;> cases c <;>
    simp [D,pairEmbed,diamondEmbed,core,Fourth.pt]

theorem D_core (v : Fin 2 → ℝ) (j : J) : D (core v,core v) j = v j.2.2.2.2 := by
  simp [D_pair]

def doubleShift : Y × Y →L[ℝ] Y × Y :=
  (shift.prod shift).comp (ContinuousLinearMap.fst ℝ Y Y)

theorem index_upper : index (Example 0) ≤ B⁻¹ := by
  have hb : 1 ≤ B := by norm_num [B]
  apply MeanGraph.upper U D (adjust 0) doubleShift (by norm_num [B]) (inv_le_one_of_one_le₀ hb)
  · intro y hy
    change max ‖shift y.1‖ ‖shift y.1‖ ≤ _
    rw [max_self]
    exact Fourth.shift_base rows other hb valid ((_root_.norm_fst_le y).trans hy)
  · intro y hy i
    change |adjust 0 i (shift y.1,shift y.1)| ≤ _
    rw [adjust_zero]
    exact Fourth.shift_image rows other hb valid ((_root_.norm_fst_le y).trans hy) i
  · intro i y hy hq he
    change |adjust 0 i (shift y.1,shift y.1)| ≤ _
    rw [adjust_zero]
    apply Fourth.shift_active rows other hb support _ _ ((_root_.norm_fst_le y).trans hy)
    · exact fun k => by simpa only [adjust_zero] using hq k
    rwa [adjust_zero] at he
  obtain ⟨y,hy,hq,j,hj⟩ := Fourth.witness rows other hb valid ⟨0,rfl⟩
  refine ⟨(y,y),by rw [Prod.norm_def,max_self]; exact hy,?_,j,?_⟩
  · intro i
    rw [adjust_zero]
    exact hq i
  change |adjust 0 j (shift y,shift y)| = 1
  rw [adjust_zero]
  exact hj

theorem near_zero {r : ℝ} (hr : 2000000/4233679 < r) :
    ∃ δ : ℝ, 0 < δ ∧ index (Example δ) < r := by
  have h : Continuous (fun δ => index (Example δ)) :=
    MeanGraph.affine_path U D first difference
  have h₀ : index (Example 0) < r := index_upper.trans_lt (by norm_num [B] at *; exact hr)
  have hh : ∀ᶠ δ in 𝓝[>] (0 : ℝ), index (Example δ) < r :=
    (h.continuousAt.eventually (gt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin.and hh).exists

variable (δ : ℝ)

def path (s : ℝ) (i : Fin 2) : StrongDual ℝ (Y × Y) :=
  start i + s • (adjust δ i - start i)

abbrev Curve (s : ℝ) := MeanGraph U D (path δ s)

theorem path_one : path δ 1 = adjust δ := by
  funext i
  simp [path]

theorem path_zero : path δ 0 = start := by
  funext i
  simp [path]

theorem path_apply (s : ℝ) (i : Fin 2) (x y : Y) :
    path δ s i (x,y) = weight i x + s *
      (q i x + δ * (weight i x - weight i y) - weight i x) := by
  change weight i x + s * (adjust δ i (x,y) - weight i x) = _
  rw [adjust_apply]

theorem path_unital (s : ℝ) : MeanGraph.Unital U D (path δ s) := by
  apply MeanGraph.unital _ _ _ (core 1,core 1)
  · rw [Prod.norm_def,max_self,core_norm]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => by simp)
  · intro j
    exact D_core 1 j
  intro i
  simp [path_apply,q_core,weight_core]

theorem path_cube (hδ : 0 < δ) {s : ℝ} (hs : 0 < s) : MeanGraph.StrictCube (path δ s) := by
  intro w hw
  let a := 1+2*s*δ
  have ha : 1 < a := lt_add_of_pos_right _ (by positivity)
  have ha' := zero_lt_one.trans ha
  let v := a⁻¹ • w
  have hv : ‖v‖ < 1 := by
    have hw' : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      (by simpa only [Real.norm_eq_abs] using hw)
    unfold v
    rw [norm_smul_of_nonneg (inv_pos.mpr ha').le]
    exact (mul_le_of_le_one_right (inv_pos.mpr ha').le hw').trans_lt (inv_lt_one_of_one_lt₀ ha)
  refine ⟨(core v,core (-v)),?_,?_⟩
  · rw [Prod.norm_def,core_norm,core_norm,norm_neg,max_self]
    exact hv
  intro i
  rw [path_apply,q_core,weight_core,weight_core,Pi.neg_apply]
  calc
    _ = a * v i := by unfold a; ring
    _ = w i := by unfold v; rw [Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ ha'.ne']

theorem continuous_path : Continuous (fun s : ℝ => index (Curve δ s)) :=
  MeanGraph.affine_path U D start (fun i => adjust δ i - start i)

theorem path_initial : index (Curve δ 0) = 1 := by
  unfold Curve
  rw [path_zero δ]
  apply MeanGraph.redundant
  intro i y
  exact (weight_le i _).trans (_root_.norm_fst_le y)

theorem continuum {r : ℝ} (hl : 2000000/4233679 < r) (hr : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ s ∈ Ioc (0:ℝ) 1, index (Curve δ s) = r := by
  obtain ⟨δ,hδ,hu⟩ := near_zero hl
  have hf : index (Curve δ 1) < r := by
    unfold Curve
    rw [path_one]
    exact hu
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' zero_le_one (continuous_path δ).continuousOn
    (show r ∈ Icc _ _ from ⟨hf.le,hr.le.trans_eq (path_initial δ).symm⟩)
  have hp : 0 < s := hs.1.lt_of_ne (by
    intro h
    subst s
    exact hr.ne (he.symm.trans (path_initial δ)))
  exact ⟨δ,hδ,s,⟨hp,hs.2⟩,he⟩

#print axioms index_upper
#print axioms near_zero
#print axioms path_cube
#print axioms continuum
end Winter.Numerical.TwoRows
