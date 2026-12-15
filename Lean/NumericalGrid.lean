import NumericalIteration

/-!
A five-node rational certificate, with twenty quadratic inequalities.
All are checked over their whole intervals by completing squares.
-/
noncomputable section
namespace Winter.Numerical
namespace Envelope
set_option maxHeartbeats 500000

inductive Knot : ℝ → ℝ → Prop
  | k0 : Knot 0 (112084/100000)
  | k1 : Knot (1/2) (75318/100000)
  | k2 : Knot (7/10) (65383/100000)
  | k3 : Knot (21/20) (52366/100000)
  | k4 : Knot (9/8) (50197/100000)

private def Majorized (k : ℝ) : Prop :=
  ∃ p : ℝ, 0 ≤ p ∧
    (∀ m a δ, Lines Knot m a δ → a ≤ p + δ + k*(1-m)) ∧
    (∀ u v, Knot u v → (1+p/2)*(2*k-v) ≤ (2*u+v)*k^2)

private theorem piece0 {k : ℝ} (hl : 0 ≤ k) (hr : k ≤ (1/2)) : Majorized k := by
  refine ⟨((112084/100000)*((1/2)-k)+(75318/100000)*(k-0))/((1/2)-0),by norm_num; linarith,
    interpolate Knot.k0 Knot.k1 (by norm_num) hl hr,?_⟩
  intro u v huv
  cases huv
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-500000/1000000)]
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-500000/1000000)]
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-500000/1000000)]
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-493211/1000000)]
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-473920/1000000)]

private theorem piece1 {k : ℝ} (hl : (1/2) ≤ k) (hr : k ≤ (7/10)) : Majorized k := by
  refine ⟨((75318/100000)*((7/10)-k)+(65383/100000)*(k-(1/2)))/((7/10)-(1/2)),by norm_num; linarith,
    interpolate Knot.k1 Knot.k2 (by norm_num) hl hr,?_⟩
  intro u v huv
  cases huv
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-700000/1000000)]
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-700000/1000000)]
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-620241/1000000)]
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-501796/1000000)]
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-500000/1000000)]

private theorem piece2 {k : ℝ} (hl : (7/10) ≤ k) (hr : k ≤ (21/20)) : Majorized k := by
  refine ⟨((65383/100000)*((21/20)-k)+(52366/100000)*(k-(7/10)))/((21/20)-(7/10)),by norm_num; linarith,
    interpolate Knot.k2 Knot.k3 (by norm_num) hl hr,?_⟩
  intro u v huv
  cases huv
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-1045918/1000000)]
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-718610/1000000)]
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-700000/1000000)]
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-700000/1000000)]
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-700000/1000000)]

private theorem piece3 {k : ℝ} (hl : (21/20) ≤ k) (hr : k ≤ (9/8)) : Majorized k := by
  refine ⟨((52366/100000)*((9/8)-k)+(50197/100000)*(k-(21/20)))/((9/8)-(21/20)),by norm_num; linarith,
    interpolate Knot.k3 Knot.k4 (by norm_num) hl hr,?_⟩
  intro u v huv
  cases huv
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-1060039/1000000)]
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-1050000/1000000)]
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-1050000/1000000)]
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-1050000/1000000)]
  · norm_num
    linarith only [hl,hr,sq_nonneg (k-1050000/1000000)]

theorem rational_certificate : Certificate Knot (9/8) := by
  constructor
  · intro u v huv
    cases huv <;> norm_num
  intro k hk hk'
  rcases le_total k (1/2) with h|h
  · exact piece0 hk h
  rcases le_total k (7/10) with h'|h'
  · exact piece1 h h'
  rcases le_total k (21/20) with h''|h''
  · exact piece2 h' h''
  exact piece3 h'' hk'

end Envelope

variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R : X →L[ℝ] Y} {q : I → StrongDual ℝ X}

theorem envelope_radius (hn : Norming R q) (ha : CubeApprox q)
    {T : X →L[ℝ] X} (hR : ‖R.comp T‖ ≤ radius T) (hT : ‖T‖ = 1) :
    25000/53021 ≤ radius T := by
  have h := Envelope.lower_radius hn ha hR hT Envelope.rational_certificate
    Envelope.Knot.k0 (by norm_num)
  exact le_trans (by norm_num) h

/-- Uniform simultaneous estimate, for any index set. -/
theorem envelope_bound [Nontrivial X] (hn : Norming R q) (ha : CubeApprox q)
    (hR : ∀ T : X →L[ℝ] X, ‖R.comp T‖ ≤ radius T) :
    25000/53021 ≤ index X :=
  lower_index fun T hT => envelope_radius hn ha (hR T) hT

#print axioms Envelope.rational_certificate
#print axioms envelope_radius
#print axioms envelope_bound
end Winter.Numerical
