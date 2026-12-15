import NumericalBall
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
A uniform lower bound for arbitrarily many simultaneous scalar constraints.
The approximation hypothesis uses one error bound for all coordinates,
including when the index set is infinite. Neither the operator nor the
individual functionals are required to attain their norms.
-/
noncomputable section
open Set
namespace Winter.Numerical
variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A deleted bound can give a radius estimate even if the remaining
inequalities define an unbounded set. -/
theorem radius_deleted {C : Set X} (hc : Convex ℝ C) (hs : ∀ x ∈ C, -x ∈ C)
    (q : StrongDual ℝ X) (h : ∀ x, ‖x‖ ≤ 1 ↔ x ∈ C ∧ |q x| ≤ 1)
    {z : X} (hz : z ∈ C) (hl : 1 < q z) (T : X →L[ℝ] X) {x : X} (hx : ‖x‖ ≤ 1) :
    (1-(q z)⁻¹) * |q (T x)| ≤ radius T := by
  have hq : ‖q‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro u hu
    rw [Real.norm_eq_abs]
    exact ((h _).mp hu.le).2
  have he : saturated q = {w ∈ C | |q.toLinearMap w| = 1} := by
    ext w
    change (‖w‖ ≤ 1 ∧ |q w| = 1) ↔ (w ∈ C ∧ |q w| = 1)
    rw [h]
    exact ⟨fun k => ⟨k.1.1,k.2⟩,fun k => ⟨⟨k.1,k.2.le⟩,k.2⟩⟩
  have hh := (h _).mp hx
  have hs' : (1-(q z)⁻¹) • x ∈ closure (convexHull ℝ (saturated q)) := by
    rw [he]
    exact subset_closure (slab hc hs q.toLinearMap hz hl hh.1 hh.2)
  have h₀ : 0 ≤ 1-(q z)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hl.le)
  have hv := closure_bound T hq hs'
  rwa [map_smul,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg h₀] at hv

/-- The norm is the maximum of the R-norm and the supremum of the
coordinate moduli. This formulation needs no bounded-family subtype. -/
def Norming (R : X →L[ℝ] Y) (q : I → StrongDual ℝ X) : Prop :=
  ∀ x : X, ∀ b : ℝ, ‖x‖ ≤ b ↔ ‖R x‖ ≤ b ∧ ∀ i, |q i x| ≤ b

def CubeApprox (q : I → StrongDual ℝ X) : Prop :=
  ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → ∀ ε : ℝ, 0 < ε →
    ∃ g : X, ‖g‖ ≤ 1 ∧ ∀ i, |q i g - y i| ≤ ε

variable {R : X →L[ℝ] Y} {q : I → StrongDual ℝ X}

def deleted (R : X →L[ℝ] Y) (q : I → StrongDual ℝ X) (i : I) : Set X :=
  {x | ‖R x‖ ≤ 1 ∧ ∀ j, j ≠ i → |q j x| ≤ 1}

theorem deleted_convex (R : X →L[ℝ] Y) (q : I → StrongDual ℝ X) (i : I) :
    Convex ℝ (deleted R q i) := by
  intro x hx y hy a b ha hb hab
  constructor
  · rw [map_add,map_smul,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
      (mul_le_mul_of_nonneg_left hy.1 hb)).trans_eq (by simpa using hab)
  intro j hj
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx.2 j hj) ha)
    (mul_le_mul_of_nonneg_left (hy.2 j hj) hb)).trans_eq (by simpa using hab)

theorem deleted_description (hn : Norming R q) (i : I) (x : X) :
    ‖x‖ ≤ 1 ↔ x ∈ deleted R q i ∧ |q i x| ≤ 1 := by
  classical
  rw [hn]
  exact ⟨fun h => ⟨⟨h.1,fun j _ => h.2 j⟩,h.2 i⟩,fun h => ⟨h.1.1,
    fun j => if e : j = i then e.symm ▸ h.2 else h.1.2 j e⟩⟩

private theorem near_coordinate (hn : Norming R q) {T : X →L[ℝ] X}
    (hT : ‖T‖ = 1) {r : ℝ} (hr : r < 1) (hbase : ‖R.comp T‖ ≤ r) :
    ∃ i : I, ∃ x : X, ‖x‖ ≤ 1 ∧ r < q i (T x) := by
  obtain ⟨x,hx,hx'⟩ := T.exists_lt_apply_of_lt_opNorm (hr.trans_eq hT.symm)
  have h : ‖R (T x)‖ ≤ r := ((R.comp T).le_opNorm x).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hx.le).trans hbase)
  have hq : ¬ ∀ i, |q i (T x)| ≤ r := fun hh => hx'.not_ge ((hn _ _).mpr ⟨h,hh⟩)
  push Not at hq
  obtain ⟨i,hi⟩ := hq
  rw [lt_abs] at hi
  rcases hi with hi|hi
  · exact ⟨i,x,hx.le,hi⟩
  exact ⟨i,-x,by simpa using hx.le,by rw [map_neg,map_neg]; linarith⟩

private theorem cancelling_vector (hn : Norming R q) (ha : CubeApprox q)
    {T : X →L[ℝ] X} (hT : ‖T‖ = 1) (hbase : ‖R.comp T‖ ≤ radius T)
    (i : I) {x : X} (hx : ‖x‖ ≤ 1) {ε c : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hc' : radius T + 2*c = 1) :
    ∃ z ∈ deleted R q i,
      q i (T x) + c*(1-ε) ≤ (radius T + c + c*ε) * q i z := by
  classical
  let t := radius T
  have ht : 0 ≤ t := radius_nonneg T
  have hc1 : c ≤ 1 := by change t + 2*c = 1 at hc'; linarith
  have htx : ‖T x‖ ≤ 1 := (T.le_opNorm _).trans (by rw [hT,one_mul]; exact hx)
  have hs := ((hn _ _).mp htx).2
  let y (j : I) := if j = i then 1 else -q j (T x)
  have hy (j : I) : |y j| ≤ 1 := by
    by_cases h : j = i <;> simp [y,h,hs j]
  obtain ⟨g,hg,hg'⟩ := ha y hy ε hε
  let B := t+c+c*ε
  have hB : 0 < B := by unfold B; positivity
  let v := T x + c • g
  have hv (j : I) : q j v = q j (T x) + c*q j g := by simp [v]
  have hRg : ‖R g‖ ≤ 1 := ((hn _ _).mp hg).1
  have hRx : ‖R (T x)‖ ≤ t := ((R.comp T).le_opNorm x).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hbase)
  have hR : ‖R v‖ ≤ B := by
    unfold v
    rw [map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    unfold B
    linarith [mul_le_mul_of_nonneg_left hRg hc.le,mul_nonneg hc.le hε.le]
  have hq (j : I) (he : j ≠ i) : |q j v| ≤ B := by
    have h₁ := hg' j
    simp only [y,if_neg he,sub_neg_eq_add] at h₁
    rw [hv,show q j (T x)+c*q j g = (1-c)*q j (T x) + c*(q j g + q j (T x)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hc1),abs_of_pos hc]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hs j) (sub_nonneg.mpr hc1))
      (mul_le_mul_of_nonneg_left h₁ hc.le)).trans_eq (by unfold B t; linarith)
  refine ⟨B⁻¹ • v,⟨?_,?_⟩,?_⟩
  · rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hB),
      inv_mul_le_iff₀ hB,mul_one]
    exact hR
  · intro j hj
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hB),inv_mul_le_iff₀ hB,mul_one]
    exact hq j hj
  change _ ≤ B * _
  rw [map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hB.ne',one_mul,hv]
  have hgi := (abs_le.mp (hg' i)).1
  simp only [y,if_pos rfl] at hgi
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hc.le)




open Filter
open scoped Topology

private theorem choose_error {t c : ℝ} (ht : t < 1) (hc : t+2*c=1)
    (h : 0 < t^2-5*t+2) :
    ∃ ε : ℝ, 0 < ε ∧ t < 1-ε ∧
      (1-ε)*(t+c+c*ε) < (1-ε-t)*((1-ε)+c*(1-ε)) := by
  have ht' : ∀ᶠ ε : ℝ in 𝓝 0, t < 1-ε :=
    (show ContinuousAt (fun _ : ℝ => t) 0 from continuousAt_const).eventually_lt
      (show ContinuousAt (fun ε : ℝ => 1-ε) 0 by fun_prop) (by simpa)
  have he : ∀ᶠ ε : ℝ in 𝓝 0, (1-ε)*(t+c+c*ε) < (1-ε-t)*((1-ε)+c*(1-ε)) := by
    have h₁ : ContinuousAt (fun ε : ℝ => (1-ε)*(t+c+c*ε)) 0 := by fun_prop
    have h₂ : ContinuousAt (fun ε : ℝ => (1-ε-t)*((1-ε)+c*(1-ε))) 0 := by fun_prop
    apply h₁.eventually_lt h₂
    rw [show c = (1-t)/2 by linarith]
    nlinarith
  exact (eventually_mem_nhdsWithin.and ((ht'.and he).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)))).exists

private theorem numerical_poly {r t l : ℝ} (ht : 0 ≤ t) (hr : t < r)
    (h : r < (r-t)*l) : 1 < l ∧ t < (1-l⁻¹)*r := by
  have hp : 0 < r-t := by linarith
  have hl : 1 < l := by
    by_contra! h'
    linarith [mul_le_mul_of_nonneg_left h' hp.le]
  refine ⟨hl,?_⟩
  rw [sub_mul,one_mul,lt_sub_iff_add_lt,add_comm,← lt_sub_iff_add_lt,
    inv_mul_lt_iff₀ (show 0 < l by linarith),mul_comm]
  exact h

theorem simultaneous_poly (hn : Norming R q) (ha : CubeApprox q)
    {T : X →L[ℝ] X} (hT : ‖T‖ = 1) (hbase : ‖R.comp T‖ ≤ radius T) :
    (radius T)^2 - 5 * radius T + 2 ≤ 0 := by
  let t := radius T
  have ht : 0 ≤ t := radius_nonneg _
  have ht1 : t ≤ 1 := (radius_le _).trans_eq hT
  by_contra! h
  have hlt : t < 1 := ht1.lt_of_ne (by
    intro he
    change t^2-5*t+2 > 0 at h
    rw [he] at h
    norm_num at h)
  let c := (1-t)/2
  have hc : 0 < c := by unfold c; linarith
  have hc' : t+2*c = 1 := by unfold c; ring
  obtain ⟨ε,hε,hr,hgap⟩ := choose_error hlt hc' h
  obtain ⟨i,x,hx,hix⟩ := near_coordinate hn hT (show 1-ε < 1 by linarith) (hbase.trans hr.le)
  obtain ⟨z,hz,hl⟩ := cancelling_vector hn ha hT hbase i hx hε hc hc'
  let B := t+c+c*ε
  have hB : 0 < B := by unfold B; positivity
  have hineq : 1-ε < (1-ε-t)*q i z := by
    apply (mul_lt_mul_iff_right₀ hB).mp
    calc
      B*(1-ε) = (1-ε)*(t+c+c*ε) := mul_comm _ _
      _ < (1-ε-t)*((1-ε)+c*(1-ε)) := hgap
      _ ≤ (1-ε-t)*(B*q i z) := mul_le_mul_of_nonneg_left
        ((add_le_add hix.le le_rfl).trans hl) (by linarith)
      _ = B*((1-ε-t)*q i z) := by ring
  obtain ⟨hl',hv⟩ := numerical_poly ht hr hineq
  have hs (x : X) (hx : x ∈ deleted R q i) : -x ∈ deleted R q i := by
    simpa [deleted] using hx
  have he := radius_deleted (deleted_convex R q i) hs (q i) (deleted_description hn i)
    hz hl' T hx
  exact hv.not_ge ((mul_le_mul_of_nonneg_left (hix.le.trans (le_abs_self _))
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hl'.le))).trans he)

theorem simultaneous_index [Nontrivial X] (hn : Norming R q) (ha : CubeApprox q)
    (hbase : ∀ T : X →L[ℝ] X, ‖R.comp T‖ ≤ radius T) :
    (5-Real.sqrt 17)/2 ≤ index X := by
  apply lower_index
  intro T hT
  have h := simultaneous_poly hn ha hT (hbase T)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have hp := Real.sqrt_nonneg 17
  by_contra! hlt
  have h' : Real.sqrt 17 < 5-2*radius T := by linarith
  nlinarith [sq_lt_sq' (by linarith : -(5-2*radius T) < Real.sqrt 17) h']

#print axioms radius_deleted
#print axioms simultaneous_poly
#print axioms simultaneous_index
end Winter.Numerical


