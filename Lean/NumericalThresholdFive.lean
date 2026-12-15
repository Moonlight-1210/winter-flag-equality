import NumericalThresholdGraph
import NumericalMeanFive

/-! Exact linear extension threshold for the five-observation graph.
Each of the forty initial intervals carries arbitrary continuous data. -/
noncomputable section
open Set MeasureTheory WithLp
namespace Winter.Numerical.Five
set_option backward.isDefEq.respectTransparency false

theorem unit_open : U.IsOpenPosMeasure := by
  constructor
  intro V ho hv
  obtain ⟨a,b,hab,hs⟩ := ho.exists_Ioo_subset hv
  apply ne_of_gt
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [show U = volume from rfl, unitInterval.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

def amplify : (Fin 5 → ℝ) →L[ℝ] Y × Y :=
  { toFun := fun v => (core ((50000/50001:ℝ) • v),core (-((50000/50001:ℝ) • v)))
    map_add' := by
      intro v w
      apply Prod.ext <;> apply WithLp.ofLp_injective <;> apply Prod.ext
      · simp [core,pt]
      · apply WithLp.ofLp_injective
        simp [core,pt,smul_add]
      · simp [core,pt]
      · apply WithLp.ofLp_injective
        simp [core,pt,smul_add,add_comm]
    map_smul' := by
      intro c v
      apply Prod.ext <;> apply WithLp.ofLp_injective <;> apply Prod.ext
      · simp [core,pt]
      · apply WithLp.ofLp_injective
        simp [core,pt,smul_smul,mul_comm]
      · simp [core,pt]
      · apply WithLp.ofLp_injective
        simp [core,pt,smul_smul,mul_comm]
    cont := by unfold core pt; fun_prop }

theorem amplify_bound : ‖amplify‖ ≤ 50000/50001 := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
  intro v hv
  let w := (50000/50001:ℝ) • v
  change ‖(core w,core (-w))‖ ≤ _
  rw [Prod.norm_def,core_norm,core_norm,norm_neg,max_self]
  unfold w
  rw [norm_smul_of_nonneg (by norm_num),hv,mul_one]

theorem amplify_section (s : ℝ) (v : Fin 5 → ℝ) (i : Fin 5) :
    adjust s i (amplify v) = v i := by
  let w := (50000/50001:ℝ) • v
  change adjust s i (core w,core (-w)) = _
  simp only [adjust_apply,q_core,weight_core,Pi.neg_apply,w,Pi.smul_apply,smul_eq_mul]
  ring

def coeff (i : Fin 5) : ℝ :=
  if i = 0 then 0 else if i = 1 ∨ i = 2 then 45 else -58

@[simp] theorem coeff0 : coeff 0 = 0 := rfl
@[simp] theorem coeff1 : coeff 1 = 45 := rfl
@[simp] theorem coeff2 : coeff 2 = 45 := rfl
@[simp] theorem coeff3 : coeff 3 = -58 := rfl
@[simp] theorem coeff4 : coeff 4 = -58 := rfl

def target (i : Fin 5) : ℝ := if coeff i < 0 then -1 else 1

theorem target_le : ‖target‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  unfold target
  split <;> norm_num

def row (j : J) : ℝ :=
  (if j.1 then 100001 else -1) * coeff j.2.2.2 / (100002 * 206 * 4)

theorem sum5 (f : Fin 5 → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

set_option maxHeartbeats 800000 in
theorem row_mass : ∑ j, |row j| = 1 := by
  simp only [J,Fintype.sum_prod_type,Fintype.sum_bool]
  norm_num [sum5,row]

theorem D_apply (y : Y × Y) (u a b : Bool) (i : Fin 5) :
    D y (u,a,b,i) = (if a then 1 else -1) * (if u then y.1 else y.2).fst +
      (if b then 1 else -1) * (if u then y.1 else y.2).snd.fst +
      weight i (if u then y.1 else y.2) := by
  cases u <;> cases a <;> cases b <;>
    simp [D,pairEmbed,diamondEmbed,weight] <;> ring

theorem sign_sum (y : Y × Y) (u : Bool) :
    (∑ a, ∑ b, ∑ i, row (u,a,b,i) * D y (u,a,b,i)) =
       ∑ i, (if u then (100001:ℝ) else -1) * coeff i / (100002 * 206) *
         weight i (if u then y.1 else y.2) := by
  simp only [Fintype.sum_bool,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [D_apply,row,if_true,Bool.false_eq_true,if_false]
  ring

theorem row_value (s : ℝ) (y : Y × Y) (h : ∀ i, adjust s i y = target i) :
    ∑ j, row j * D y j = 50000/50001 := by
  simp only [J,Fintype.sum_prod_type]
  rw [Fintype.sum_bool,sign_sum,sign_sum]
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  change adjust s 1 (pt y.1.fst y.1.snd.fst y.1.snd.snd, y.2) = _ at h1
  change adjust s 2 (pt y.1.fst y.1.snd.fst y.1.snd.snd, y.2) = _ at h2
  change adjust s 3 (pt y.1.fst y.1.snd.fst y.1.snd.snd, y.2) = _ at h3
  change adjust s 4 (pt y.1.fst y.1.snd.fst y.1.snd.snd, y.2) = _ at h4
  simp only [adjust_apply,q1,q2,q3,q4] at h1 h2 h3 h4
  norm_num [weight,pt,target] at h1 h2 h3 h4
  norm_num [sum5,weight]
  linarith only [h1,h2,h3,h4]

abbrev Input (p : unitInterval) :=
  (J → C(Iic p,ℝ)) × (Fin 5 → ℝ)

local instance initial_compact (p : unitInterval) : CompactSpace (Iic p) :=
  isCompact_iff_compactSpace.mp isClosed_Iic.isCompact
def Interpolates (s : ℝ) (p : unitInterval) (K : ℝ) : Prop :=
  ∃ T : Input p →L[ℝ] Example s, ‖T‖ ≤ K ∧
    ∀ x, (∀ i, MeanGraph.Q U D (adjust s) i (T x) = x.2 i) ∧
      (∀ j, ∀ z : Iic p, MeanGraph.R U D (adjust s) (T x) j z = x.1 j z)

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
  have hr := MeanGraph.boundary_lift_iff U D (adjust s) isClosed_Iic isClosed_Iic.isGδ hc e he
    amplify amplify_bound (amplify_section s) hK target target_le row row_mass (row_value s)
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
    (u : Example s) (hv : ∀ i, MeanGraph.Q U D (adjust s) i u = target i)
    (hf : ∀ j z, z ∈ Iic p → MeanGraph.R U D (adjust s) u j z = obstruction_data j) :
    (50000/50001 + (p:ℝ))/(1-p) < ‖u‖ := by
  let _ := unit_open
  have hc : (Iic p ∩ closure (Iic p)ᶜ).Nonempty := by
    rw [compl_Iic,closure_Ioi' (show (Ioi p).Nonempty from ⟨1,hp⟩)]
    exact ⟨p,by simp⟩
  have hm : U.real (Iic p) = p := by
    rw [measureReal_def,show U = volume from rfl,unitInterval.volume_Iic,ENNReal.toReal_ofReal p.property.1]
  have ha (j) (z) (hz : z ∈ Iic p) :
      row j * MeanGraph.R U D (adjust s) u j z = -|row j| := by
    rw [hf j z hz]
    unfold obstruction_data
    split
    · next hj => rw [abs_of_neg hj]; ring
    · next hj => rw [abs_of_nonneg (le_of_not_gt hj)]; ring
  have h := MeanGraph.obstruction U D (adjust s) isClosed_Iic hc target row row_mass
    (row_value s) u le_rfl hv ha
  rw [hm,mul_comm] at h
  exact (div_lt_iff₀ (sub_pos.mpr (show (p:ℝ) < 1 from hp))).mpr h

#print axioms row_mass
#print axioms row_value
#print axioms interpolates_iff
#print axioms contraction_iff
#print axioms strict_cost
end Winter.Numerical.Five
