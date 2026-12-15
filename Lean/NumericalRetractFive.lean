import NumericalThresholdFive

/-! A strict obstruction to a unital contractive extension operator at
s = 0. The continuous functions are tested on each of the forty copies. -/
noncomputable section
open Set MeasureTheory WithLp
namespace Winter.Numerical.Five
set_option backward.isDefEq.respectTransparency false

local instance initial_compact' (p : unitInterval) : CompactSpace (Iic p) :=
  isCompact_iff_compactSpace.mp isClosed_Iic.isCompact

/-- A unital contractive simultaneous extension of boundary functions. -/
def Retracts (s : ℝ) (p : unitInterval) : Prop :=
  ∃ T : Input p →L[ℝ] Example s, ‖T‖ ≤ 1 ∧
    (∀ x, (∀ i, MeanGraph.Q U D (adjust s) i (T x) = x.2 i) ∧
      (∀ j, ∀ z : Iic p, MeanGraph.R U D (adjust s) (T x) j z = x.1 j z)) ∧
    (∀ j z, MeanGraph.R U D (adjust s) (T 1) j z = 1)

def total : StrongDual ℝ Y := ∑ i, weight i

theorem total_apply (y : Y) : total y = ∑ i, weight i y := by
  simp [total]

def side (y : Y × Y) (u : Bool) : Y := if u then y.1 else y.2

theorem total_dominates (y : Y × Y) (hy : ∀ k, 0 ≤ D y k) (j : J) :
    D y j ≤ total (side y j.1) := by
  rcases j with ⟨u,a,b,i⟩
  have h₀ (l) : 0 ≤ weight l (side y u) := by
    have hp := hy (u,true,true,l)
    have hm := hy (u,false,false,l)
    simp only [D_apply,if_true,Bool.false_eq_true,if_false] at hp hm
    unfold side
    linarith
  obtain ⟨l,hl⟩ := exists_ne i
  have hh : D y (u,a,b,i) ≤ weight i (side y u) + weight l (side y u) := by
    have hm := hy (u,!a,!b,l)
    rw [D_apply] at hm ⊢
    unfold side
    cases a <;> cases b <;> simp at hm ⊢ <;> linarith
  apply hh.trans
  rw [total_apply]
  have he := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({l,i} : Finset (Fin 5)) ⊆ Finset.univ from Finset.subset_univ _)
    (f := fun n => weight n (side y u)) (fun t _ _ => h₀ t)
  rw [Finset.sum_pair hl,add_comm] at he
  exact he

theorem total_relation (y : Y × Y) (hy : ∀ i, adjust 0 i y = 0) :
    total y.2 = 100001 * total y.1 := by
  rw [total_apply,total_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he := hy i
  rw [adjust_apply,zero_mul] at he
  linarith

variable {p : unitInterval}

def singleInput (p : unitInterval) (j : J) : Input p :=
  ((fun k => if k = j then 1 else 0),0)

theorem single_norm (p : unitInterval) (j : J) :
    ‖(1 : Input p) - (2:ℝ) • singleInput p j‖ ≤ 1 := by
  rw [Prod.norm_def,max_le_iff]
  constructor
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro z
    by_cases h : k = j <;> norm_num [singleInput,h]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  norm_num [singleInput]

theorem singles_norm (p : unitInterval) : ‖∑ j, singleInput p j‖ ≤ 1 := by
  rw [Prod.norm_def,max_le_iff]
  constructor
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro z
    simp [singleInput,Prod.fst_sum,Finset.sum_apply]
  simp [singleInput,Prod.snd_sum]

def multiplier (j : J) : ℝ := if j.1 then 100001 else 1

theorem multiplier_sum : ∑ j, multiplier j = 2000040 := by
  simp only [J,multiplier,Fintype.sum_prod_type,Fintype.sum_bool]
  norm_num

theorem retracts_necessary (p : unitInterval) (hp : p < 1) (h : Retracts 0 p) :
    (p:ℝ) < 1/400008 := by
  let _ := unit_open
  obtain ⟨T,ht,he,h1⟩ := h
  let L := MeanGraph.L U D (adjust 0)
  let R := MeanGraph.R U D (adjust 0)
  let P := total.comp ((ContinuousLinearMap.snd ℝ Y Y).comp (L.comp T))
  have bound (x : Input p) (hx : ‖x‖ ≤ 1) : ‖R (T x)‖ ≤ 1 :=
    ((MeanGraph.norming U D (adjust 0) _ _).mp ((T.le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ht))).1
  have hupper (x : Input p) (hx : ‖x‖ ≤ 1) : P x ≤ 5 := by
    change total (L (T x)).2 ≤ _
    rw [total_apply]
    have hy : ‖(L (T x)).2‖ ≤ 1 :=
      (norm_snd_le (L (T x))).trans ((MeanGraph.norm_L_le U D (adjust 0) (T x)).trans (bound x hx))
    calc
      _ ≤ ∑ _ : Fin 5, (1:ℝ) := Finset.sum_le_sum fun i _ =>
        (le_abs_self _).trans ((weight_le i _).trans hy)
      _ = 5 := by norm_num
  have hpiece (j : J) : multiplier j * (p:ℝ) < P (singleInput p j) := by
    let u := T (singleInput p j)
    let y := L u
    let f (k : J) := R (T (1 - (2:ℝ) • singleInput p j)) k
    have hf (k) : ‖f k‖ ≤ 1 := (norm_le_pi_norm _ k).trans (bound _ (single_norm p j))
    have h1' (k) : R (T 1) k = 1 := ContinuousMap.ext (h1 k)
    have hval (k) : f k = 1 - (2:ℝ) • (R u k) := by
      unfold f
      rw [map_sub,map_smul,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,h1']
    have hm (k) : mean U (f k) = 1 - 2 * D y k := by
      have heq : D y k = mean U (R u k) :=
        congrFun (MeanGraph.coordinates U D (adjust 0) u).1 k
      rw [hval,map_sub,map_smul,smul_eq_mul,mean_one,heq]
    have hy (k) : 0 ≤ D y k := by
      have hb := (mean_le U (f k)).trans (hf k)
      rw [hm,abs_le] at hb
      linarith
    have hstrict : (p:ℝ) < D y j := by
      have hc : (Iic p ∩ closure (Iic p)ᶜ).Nonempty := by
        rw [compl_Iic,closure_Ioi' (show (Ioi p).Nonempty from ⟨1,hp⟩)]
        exact ⟨p,by simp⟩
      have hg (z) (hz : z ∈ Iic p) : f j z = -1 := by
        have hu : R u j z = 1 := by
          have hw := (he (singleInput p j)).2 j ⟨z,hz⟩
          simpa [R,u,singleInput] using hw
        rw [hval,ContinuousMap.sub_apply,ContinuousMap.smul_apply,hu]
        norm_num
      have hr := mean_strict U isClosed_Iic hc (hf j) hg
      rw [hm,measureReal_def,show U = volume from rfl,unitInterval.volume_Iic,
        ENNReal.toReal_ofReal p.property.1] at hr
      linarith
    have hr := total_relation y (he (singleInput p j)).1
    have hv := hstrict.trans_le (total_dominates y hy j)
    change multiplier j * (p:ℝ) < total y.2
    unfold multiplier
    unfold side at hv
    split <;> rename_i hj <;> simp [hj] at hv <;> linarith
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset J).Nonempty)
    (fun j _ => hpiece j)
  rw [← Finset.sum_mul,multiplier_sum,← map_sum] at hsum
  linarith [hupper _ (singles_norm p)]

def coreLinear : (Fin 5 → ℝ) →L[ℝ] Y :=
  { toFun := core
    map_add' := by
      intro v w
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [core,pt]
      apply WithLp.ofLp_injective
      simp [core,pt]
    map_smul' := by
      intro c v
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [core,pt]
      apply WithLp.ofLp_injective
      simp [core,pt]
    cont := by unfold core pt; fun_prop }

def DataPositive (x : Input p) : Prop := (∀ i, 0 ≤ x.2 i) ∧ ∀ j t, 0 ≤ x.1 j t

theorem data_pm {x : Input p} (hx : ‖x‖ ≤ 1) :
    DataPositive (1+x) ∧ DataPositive (1-x) := by
  rw [Prod.norm_def,max_le_iff] at hx
  have hv i : -1 ≤ x.2 i ∧ x.2 i ≤ 1 := abs_le.mp (by
    rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hx.2)
  have hu j t : -1 ≤ x.1 j t ∧ x.1 j t ≤ 1 := abs_le.mp (by
    rw [← Real.norm_eq_abs]
    exact ((x.1 j).norm_coe_le_norm t).trans ((norm_le_pi_norm _ j).trans hx.1))
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i
    change 0 ≤ 1 + x.2 i
    linarith [hv i]
  · intro j t
    change 0 ≤ 1 + x.1 j t
    linarith [hu j t]
  · intro i
    exact sub_nonneg.mpr (hv i).2
  intro j t
  exact sub_nonneg.mpr (hu j t).2

theorem retracts_of_rows (s : ℝ)
    (G : J → Input p →L[ℝ] C(unitInterval,ℝ)) (A B : Fin 5 → StrongDual ℝ (Input p))
    (hme : ∀ x u a b i, mean U (G (u,a,b,i) x) = if u then A i x else B i x)
    (hiso : ∀ x i, 100001 * A i x - B i x = 100000 * x.2 i)
    (hpos : ∀ x, DataPositive x → ∀ j t, 0 ≤ G j x t)
    (hunit : ∀ j t, G j 1 t = 1)
    (hres : ∀ x j, ∀ t : Iic p, G j x t = x.1 j t) :
    Retracts s p := by
  let Y₀ := (coreLinear.comp (ContinuousLinearMap.pi A)).prod
    (coreLinear.comp (ContinuousLinearMap.pi B))
  let V := ContinuousLinearMap.snd ℝ (J → C(Iic p,ℝ)) (Fin 5 → ℝ)
  have hs (x) (i) : adjust s i (Y₀ x) = V x i := by
    change adjust s i (core (fun n => A n x),core (fun n => B n x)) = x.2 i
    rw [adjust_apply,q_core,weight_core,weight_core]
    linarith [hiso x i]
  have hm (x) (j) : mean U (G j x) = D (Y₀ x) j := by
    rcases j with ⟨u,a,b,i⟩
    rw [hme,D_apply]
    change _ = (if a then _ else _) * (if u then core (fun n => A n x) else core (fun n => B n x)).fst +
      (if b then _ else _) * (if u then core (fun n => A n x) else core (fun n => B n x)).snd.fst +
      weight i (if u then core (fun n => A n x) else core (fun n => B n x))
    cases u <;> simp [core,weight,pt]
  let T : Input p →L[ℝ] Example s :=
    (Y₀.prod ((ContinuousLinearMap.pi G).prod V)).codRestrict _ (by
      intro x
      change (D (Y₀ x) - (fun j => mean U (G j x)), V x - (fun i => adjust s i (Y₀ x))) = (0,0)
      exact Prod.ext (sub_eq_zero.mpr (funext (hm x)).symm)
        (sub_eq_zero.mpr (funext (hs x)).symm))
  refine ⟨T,?_,fun x => ⟨hs x,hres x⟩,hunit⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
  intro x hx
  apply (MeanGraph.norming U D (adjust s) _ _).mpr
  constructor
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro t
    change ‖G j x t‖ ≤ 1
    have hp := hpos _ (data_pm hx.le).1 j t
    have hn := hpos _ (data_pm hx.le).2 j t
    rw [map_add,ContinuousMap.add_apply,hunit] at hp
    rw [map_sub,ContinuousMap.sub_apply,hunit] at hn
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  intro i
  change |adjust s i (Y₀ x)| ≤ 1
  rw [hs,← Real.norm_eq_abs]
  exact (norm_le_pi_norm x.2 i).trans ((norm_snd_le x).trans hx.le)

private theorem fill_means
    (C : J → StrongDual ℝ (Input p)) {z : ℝ} (hz : z < 1/400008)
    (hc : ∀ j, C j 1 = z)
    (hpos : ∀ x, DataPositive x → ∀ j, 0 ≤ C j x) :
    ∃ A B : Fin 5 → StrongDual ℝ (Input p),
      (∀ x i, 100001 * A i x - B i x = 100000 * x.2 i) ∧
      (∀ i, A i 1 = 1 ∧ B i 1 = 1) ∧
      (∀ x, DataPositive x → ∀ u a b i, C (u,a,b,i) x ≤ if u then A i x else B i x) := by
  let V (i : Fin 5) : StrongDual ℝ (Input p) :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (J → C(Iic p,ℝ)) (Fin 5 → ℝ))
  let B (i) := (∑ a : Bool, ∑ b : Bool, ((100001 : ℝ) • C (true,a,b,i) + C (false,a,b,i))) +
    (1 - 400008*z) • V i
  let A (i) := ((100001:ℝ)⁻¹) • ((100000:ℝ) • V i + B i)
  have hb (x : Input p) (i) : B i x =
      (∑ a : Bool, ∑ b : Bool, (100001 * C (true,a,b,i) x + C (false,a,b,i) x)) +
      (1-400008*z)*x.2 i := by
    simp [B,V]
  have ha (x : Input p) (i) : A i x = (100001:ℝ)⁻¹ * (100000 * x.2 i + B i x) := rfl
  refine ⟨A,B,?_,?_,?_⟩
  · intro x i
    rw [ha]
    ring
  · intro i
    rw [ha,hb,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
    simp only [hc]
    rw [show (1 : Input p).2 i = 1 from rfl]
    constructor <;> ring
  intro x hx u a b i
  let w (a b : Bool) := 100001 * C (true,a,b,i) x + C (false,a,b,i) x
  have hw (a b) : 0 ≤ w a b :=
    add_nonneg (mul_nonneg (by norm_num) (hpos x hx _)) (hpos x hx _)
  have hsum : w a b ≤ ∑ c : Bool, ∑ d : Bool, w c d := by
    apply (Finset.single_le_sum (s := Finset.univ) (fun d _ => hw a d) (Finset.mem_univ b)).trans
    exact Finset.single_le_sum (fun c _ => Finset.sum_nonneg (fun d _ => hw c d)) (Finset.mem_univ a)
  have hle : w a b ≤ B i x := by
    rw [hb]
    exact hsum.trans (le_add_of_nonneg_right (mul_nonneg (by linarith) (hx.1 i)))
  unfold w at hle
  cases u
  · simp only [Bool.false_eq_true,if_false]
    linarith only [hle,hpos x hx (true,a,b,i)]
  simp only [if_true,ha]
  linarith only [hle,hpos x hx (false,a,b,i),hx.1 i]

theorem retracts_sufficient (s : ℝ) (p : unitInterval) (hp : (p:ℝ) < 1/400008) :
    Retracts s p := by
  have hm : U.real (Iic p) = p := by
    rw [measureReal_def,show U = volume from rfl,unitInterval.volume_Iic,ENNReal.toReal_ofReal p.property.1]
  obtain ⟨b,he,hh,hz⟩ := cutoff_with_mean U isClosed_Iic isClosed_Iic.isGδ (hm.trans_lt hp)
  let z := mean U b
  have hden : 0 < 1-z := by change z < 1/400008 at hz; linarith
  let e : C(unitInterval,Iic p) :=
    ⟨fun t => ⟨min t p,min_le_right t p⟩,(continuous_id.min continuous_const).subtype_mk _⟩
  have he' (t : Iic p) : e t = t := Subtype.ext (min_eq_left t.property)
  let F (j : J) := (ContinuousMap.compCLM ℝ ℝ e).comp
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (J → C(Iic p,ℝ)) (Fin 5 → ℝ)))
  let P (j) := (ContinuousLinearMap.mul ℝ C(unitInterval,ℝ) b).comp (F j)
  let C (j) := (mean U).comp (P j)
  have hP (j) : P j 1 = b := by
    ext t
    change b t * 1 = _
    rw [mul_one]
  have hC (j) : C j 1 = z := by
    change mean U (P j 1) = _
    rw [hP]
  have hpos (x : Input p) (hx : DataPositive x) (j) : 0 ≤ C j x := by
    change 0 ≤ mean U (P j x)
    rw [mean_apply]
    apply integral_nonneg
    intro t
    exact mul_nonneg (hh t).1 (hx.2 j (e t))
  obtain ⟨A,B,hi,hu,hdom⟩ := fill_means C hz hC hpos
  let W (j : J) := if j.1 then A j.2.2.2 else B j.2.2.2
  let d (j) := (1-z)⁻¹ • (W j - C j)
  let G (j) := P j + (d j).smulRight (1-b)
  have hval (x : Input p) (j) (t) :
      G j x t = b t * x.1 j (e t) + ((1-z)⁻¹ * (W j x - C j x)) * (1-b t) := rfl
  refine retracts_of_rows s G A B ?_ hi ?_ ?_ ?_
  · intro x u a c i
    let j : J := (u,a,c,i)
    change mean U (P j x + d j x • (1-b)) = _
    rw [map_add,map_smul,map_sub,mean_one,smul_eq_mul]
    have hw : W j x = if u then A i x else B i x := by cases u <;> rfl
    rw [← hw]
    change C j x + ((1-z)⁻¹ * (W j x - C j x)) * (1-z) = _
    field_simp
    ring
  · intro x hx j t
    have hw : C j x ≤ W j x := by
      rcases j with ⟨u,a,c,i⟩
      have h := hdom x hx u a c i
      cases u <;> exact h
    rw [hval]
    exact add_nonneg (mul_nonneg (hh t).1 (hx.2 _ _))
      (mul_nonneg (mul_nonneg (inv_pos.mpr hden).le (sub_nonneg.mpr hw)) (sub_nonneg.mpr (hh t).2))
  · intro j t
    have hw : W j 1 = 1 := by
      unfold W
      split
      · exact (hu _).1
      exact (hu _).2
    rw [hval,hw,hC,inv_mul_cancel₀ hden.ne']
    change b t * 1 + 1 * (1-b t) = 1
    ring
  intro x j t
  rw [hval,(he _).mp t.property,he']
  ring

theorem retracts_iff (p : unitInterval) (hp : p < 1) :
    Retracts 0 p ↔ (p:ℝ) < 1/400008 :=
  ⟨retracts_necessary p hp,retracts_sufficient 0 p⟩

/-- An explicit interval length with contractive linear extension and
no unital contractive linear extension. -/
theorem separated_thresholds :
    ∃ p : unitInterval, 0 < p ∧ p < 1 ∧ Interpolates 0 p 1 ∧ ¬ Retracts 0 p := by
  let p : unitInterval := ⟨1/200004,by constructor <;> norm_num⟩
  have hp : p < 1 := by change (1:ℝ)/200004 < 1; norm_num
  refine ⟨p,?_,hp,(contraction_iff 0 p hp).mpr ?_,fun h => ?_⟩
  · change (0:ℝ) < 1/200004
    norm_num
  · change (1:ℝ)/200004 < 1/100002
    norm_num
  have hh := (retracts_iff p hp).mp h
  change (1:ℝ)/200004 < 1/400008 at hh
  norm_num at hh

#print axioms separated_thresholds
#print axioms retracts_necessary
#print axioms retracts_sufficient
#print axioms retracts_iff
end Winter.Numerical.Five
