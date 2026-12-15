import NumericalSquare

/-! A single cube row fixes the full extension profile while the
ordinary and rank-one indices vary together. -/
noncomputable section
open Set WithLp MeasureTheory
namespace Winter.Numerical.Five.Square
set_option backward.isDefEq.respectTransparency false

def target : Fin 5 → ℝ := 1

theorem target_le : ‖target‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => by simp [target])

def row (j : J) : ℝ :=
  if j.2.2.2 = 3 then (if j.1 then 100001 else -1) / (100002*4) else 0

set_option maxHeartbeats 800000 in
theorem row_mass : ∑ j, |row j| = 1 := by
  simp only [J,Fintype.sum_prod_type,Fintype.sum_bool]
  norm_num [sum5,row,Fin.ext_iff]

set_option maxHeartbeats 800000 in
theorem row_value (A : ℝ) (y : Y × Y) (h : ∀ i, obs A i y = target i) :
    ∑ j, row j * D y j = 50000/50001 := by
  simp only [J,Fintype.sum_prod_type,Fintype.sum_bool]
  have h3 := h 3
  rw [obs_apply,show slope 3 = 0 from rfl,show rate A 3 = 0 from rfl,
    show target 3 = 1 from rfl] at h3
  norm_num [sum5,row,Fin.ext_iff,D_apply]
  linarith only [h3]

local instance initial_compact (p : unitInterval) : CompactSpace (Iic p) :=
  isCompact_iff_compactSpace.mp isClosed_Iic.isCompact
def Interpolates (s : ℝ) (p : unitInterval) (K : ℝ) : Prop :=
  ∃ T : Input p →L[ℝ] Space s, ‖T‖ ≤ K ∧
    ∀ x, (∀ i, MeanGraph.Q U D (obs s) i (T x) = x.2 i) ∧
      (∀ j, ∀ z : Iic p, MeanGraph.R U D (obs s) (T x) j z = x.1 j z)

theorem interpolates_iff (s : ℝ) (p : unitInterval) (hp : p < 1) (K : ℝ) (hK : 1 ≤ K) :
    Interpolates s p K ↔ 50000/50001 + (p:ℝ) < (1-p)*K := by
  let _ := unit_open
  let e : C(unitInterval,Iic p) :=
    ⟨fun t => ⟨min t p,min_le_right t p⟩,(continuous_id.min continuous_const).subtype_mk _⟩
  have he (z : Iic p) : e z = z := Subtype.ext (min_eq_left z.property)
  have hc : (Iic p ∩ closure (Iic p)ᶜ).Nonempty := by
    rw [compl_Iic,closure_Ioi' (show (Ioi p).Nonempty from ⟨1,hp⟩)]
    exact ⟨p,by simp⟩
  have hm : U.real (Iic p) = p := by
    rw [measureReal_def,show U = volume from rfl,unitInterval.volume_Iic,ENNReal.toReal_ofReal p.property.1]
  have hr := MeanGraph.boundary_lift_iff U D (obs s) isClosed_Iic isClosed_Iic.isGδ hc e he
    amplify amplify_bound (amplifier s) hK target target_le row row_mass (row_value s)
  rw [hm] at hr
  exact hr

/-- The first threshold is strict, even for a contractive extension
operator that need not be positive. -/
theorem contraction_iff (s : ℝ) (p : unitInterval) (hp : p < 1) :
    Interpolates s p 1 ↔ (p:ℝ) < 1/100002 := by
  rw [interpolates_iff s p hp 1 le_rfl]
  constructor <;> intro h <;> linarith

def obstruction_data (j : J) : ℝ := if row j < 0 then 1 else -1

theorem obstruction_sign (j : J) : |obstruction_data j| = 1 := by
  unfold obstruction_data
  split <;> norm_num

/-- This single choice of input fails at equality, including the
critical length p=1/100002, even for nonlinear choices of extension. -/
theorem strict_cost (s : ℝ) (p : unitInterval) (hp : p < 1)
    (u : Space s) (hv : ∀ i, MeanGraph.Q U D (obs s) i u = target i)
    (hf : ∀ j z, z ∈ Iic p → MeanGraph.R U D (obs s) u j z = obstruction_data j) :
    (50000/50001 + (p:ℝ))/(1-p) < ‖u‖ := by
  let _ := unit_open
  have hc : (Iic p ∩ closure (Iic p)ᶜ).Nonempty := by
    rw [compl_Iic,closure_Ioi' (show (Ioi p).Nonempty from ⟨1,hp⟩)]
    exact ⟨p,by simp⟩
  have hm : U.real (Iic p) = p := by
    rw [measureReal_def,show U = volume from rfl,unitInterval.volume_Iic,ENNReal.toReal_ofReal p.property.1]
  have ha (j) (z) (hz : z ∈ Iic p) :
      row j * MeanGraph.R U D (obs s) u j z = -|row j| := by
    rw [hf j z hz]
    unfold obstruction_data
    split
    · next hj => rw [abs_of_neg hj]; ring
    · next hj => rw [abs_of_nonneg (le_of_not_gt hj)]; ring
  have h := MeanGraph.obstruction U D (obs s) isClosed_Iic hc target row row_mass
    (row_value s) u le_rfl hv ha
  rw [hm,mul_comm] at h
  exact (div_lt_iff₀ (sub_pos.mpr (show (p:ℝ) < 1 from hp))).mpr h

#print axioms row_mass
#print axioms row_value
#print axioms interpolates_iff
#print axioms contraction_iff
#print axioms strict_cost
end Winter.Numerical.Five.Square
