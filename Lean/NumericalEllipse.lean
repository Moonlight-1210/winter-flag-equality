import NumericalSimultaneous

/-!
An elliptical constraint on each pair of scalar coordinates xᵢ, (Tx)ᵢ.
Rather than discard the remaining weight in the slab construction, we
use the two supporting segments at x and -x with their exact weights.
The deleted convex body can be unbounded. Attainment is never used.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace Winter.Numerical
variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem saturated_segment {C : Set X} (hc : Convex ℝ C)
    (q : StrongDual ℝ X) (h : ∀ x, ‖x‖ ≤ 1 ↔ x ∈ C ∧ |q x| ≤ 1)
    {z : X} (hz : z ∈ C) (hl : 1 < q z) (T : X →L[ℝ] X) {x : X} (hx : ‖x‖ ≤ 1) :
    |(q z-1)*q (T x) + (1-q x)*q (T z)| ≤ (q z-q x)*radius T := by
  have hq : ‖q‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro u hu
    rw [Real.norm_eq_abs]
    exact ((h _).mp hu.le).2
  obtain ⟨h₁,h₂⟩ := (h x).mp hx
  have h₃ := (abs_le.mp h₂).2
  have hp : 0 < q z - q x := by linarith
  let a := (q z-1)/(q z-q x)
  let b := (1-q x)/(q z-q x)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hl.le) hp.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr h₃) hp.le
  have hs : a+b = 1 := by unfold a b; field_simp; ring
  have he : |q (a • x + b • z)| = 1 := by
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have he' : a*q x + b*q z = 1 := by unfold a b; field_simp; ring
    rw [he',abs_one]
  have hv := saturated_bound T hq
    (show a • x + b • z ∈ saturated q from ⟨(h _).mpr ⟨hc h₁ hz ha hb hs,he.le⟩,he⟩)
  rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hv
  rw [mul_comm _ (radius T),← div_le_iff₀ hp,← abs_of_pos hp,← abs_div]
  convert hv using 2 <;> try rfl
  unfold a b
  field_simp

theorem sharp_deleted {C : Set X} (hc : Convex ℝ C)
    (q : StrongDual ℝ X) (h : ∀ x, ‖x‖ ≤ 1 ↔ x ∈ C ∧ |q x| ≤ 1)
    {z : X} (hz : z ∈ C) (T : X →L[ℝ] X) {x : X} (hx : ‖x‖ ≤ 1)
    (ht : radius T < q (T x)) :
    (q (T x) - radius T) * (q z - 1) ≤ radius T * (1-(q x)^2) := by
  obtain ⟨hm,hp⟩ := abs_le.mp ((h _).mp hx).2
  by_cases hl : 1 < q z
  · have h₁ := (abs_le.mp (saturated_segment hc q h hz hl T hx)).2
    have h₂ := (abs_le.mp (saturated_segment hc q h hz hl T
      (x := -x) (by simpa using hx))).1
    rw [map_neg,map_neg,map_neg] at h₂
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+q x by linarith),
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1-q x by linarith)]
  exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.le) (sub_nonpos.mpr (le_of_not_gt hl))).trans
    (mul_nonneg (radius_nonneg _) (by nlinarith))

variable {R : X →L[ℝ] Y} {q : I → StrongDual ℝ X}

theorem ellipse_pos (hn : Norming R q) (ha : CubeApprox q)
    {T : X →L[ℝ] X} (hT : ‖T‖ = 1) (hbase : ‖R.comp T‖ ≤ radius T)
    (i : I) {x : X} (hx : ‖x‖ ≤ 1) (hp : radius T < q i (T x)) :
    (q i (T x) - radius T)^2 ≤ radius T*((1+radius T)/2)*(1-(q i x)^2) := by
  let t := radius T
  let p := q i (T x)
  let m := q i x
  let c := (1-t)/2
  have ht : 0 ≤ t := radius_nonneg _
  have htx : ‖T x‖ ≤ 1 := (T.le_opNorm _).trans (by rw [hT,one_mul]; exact hx)
  have hp1 : p ≤ 1 := (le_abs_self _).trans (((hn _ _).mp htx).2 i)
  have ht' : t < 1 := hp.trans_le hp1
  have hc : 0 < c := by unfold c; linarith
  have hc' : t+2*c=1 := by unfold c; ring
  have hlim (ε : ℝ) (hε : 0 < ε) :
      (p-t)*(p-t-2*c*ε) ≤ (t+c+c*ε)*(t*(1-m^2)) := by
    obtain ⟨z,hz,hl⟩ := cancelling_vector hn ha hT hbase i hx hε hc hc'
    have hdel := sharp_deleted (deleted_convex R q i) (q i) (deleted_description hn i)
      hz T hx hp
    have hB : 0 < t+c+c*ε := by positivity
    have hgap : p-t-2*c*ε ≤ (t+c+c*ε)*(q i z-1) := by
      change p+c*(1-ε) ≤ (t+c+c*ε)*q i z at hl
      linarith
    apply (mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hp.le)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hdel hB.le
  by_contra! h
  have h₁ : ContinuousAt (fun ε : ℝ => (t+c+c*ε)*(t*(1-m^2))) 0 := by fun_prop
  have h₂ : ContinuousAt (fun ε : ℝ => (p-t)*(p-t-2*c*ε)) 0 := by fun_prop
  have hev : ∀ᶠ ε : ℝ in 𝓝 0, (t+c+c*ε)*(t*(1-m^2)) < (p-t)*(p-t-2*c*ε) := by
    apply h₁.eventually_lt h₂
    change t*((1+t)/2)*(1-m^2) < (p-t)^2 at h
    unfold c
    linarith
  obtain ⟨ε,hε,he⟩ := (eventually_mem_nhdsWithin.and
    (hev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  exact he.not_ge (hlim ε hε)


theorem ellipse_bound (hn : Norming R q) (ha : CubeApprox q)
    {T : X →L[ℝ] X} (hT : ‖T‖ = 1) (hbase : ‖R.comp T‖ ≤ radius T)
    {r : ℝ} (ht : radius T ≤ r) (i : I) {x : X} (hx : ‖x‖ ≤ 1) :
    |q i (T x)| ≤ r ∨ (|q i (T x)| - r)^2 ≤ r*((1+r)/2)*(1-(q i x)^2) := by
  by_cases hp : |q i (T x)| ≤ r
  · exact Or.inl hp
  right
  have hlt := ht.trans_lt (lt_of_not_ge hp)
  have h : (|q i (T x)| - radius T)^2 ≤ radius T*((1+radius T)/2)*(1-(q i x)^2) := by
    rcases le_total 0 (q i (T x)) with h|h
    · rw [abs_of_nonneg h] at hlt ⊢
      exact ellipse_pos hn ha hT hbase i hx hlt
    rw [abs_of_nonpos h] at hlt ⊢
    simpa using ellipse_pos hn ha hT hbase i (x := -x) (by simpa using hx) (by simpa using hlt)
  have ht' := radius_nonneg T
  have hr := ht'.trans ht
  have hm := abs_le.mp (((hn _ _).mp hx).2 i)
  have hsq : 0 ≤ 1-(q i x)^2 := by nlinarith [hm.1,hm.2]
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right ?_ hsq))
  · exact pow_le_pow_left₀ (sub_nonneg.mpr (lt_of_not_ge hp).le)
      (sub_le_sub_left ht _) _
  exact mul_le_mul ht (by linarith) (by linarith) hr

theorem ellipse (hn : Norming R q) (ha : CubeApprox q)
    {T : X →L[ℝ] X} (hT : ‖T‖ = 1) (hbase : ‖R.comp T‖ ≤ radius T)
    (ht : radius T < 9/20) (i : I) {x : X} (hx : ‖x‖ ≤ 1) :
    |q i (T x)| ≤ 9/20 ∨ (|q i (T x)| - 9/20)^2 ≤ (9/20)*(29/40)*(1-(q i x)^2) := by
  rw [show (29:ℝ)/40 = (1+9/20)/2 by norm_num]
  exact ellipse_bound hn ha hT hbase ht.le i hx

#print axioms sharp_deleted
#print axioms ellipse_bound
#print axioms ellipse
end Winter.Numerical
