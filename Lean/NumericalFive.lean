import NumericalCounterexample

/-! Five scalar constraints and an operator whose cube component receives
the second coordinate. The index estimate allows a small perturbation
in the constraint values on the input side. -/
noncomputable section
open WithLp Set
namespace Winter.Numerical.Five
open SeqGraph

theorem finite_cube_faces (I : Type) [Fintype I] [Nonempty I] : BallFaces (I → ℝ) := by
  classical
  let f : I → StrongDual ℝ (I → ℝ) := fun i => ContinuousLinearMap.proj i
  refine ⟨_,f,inferInstance,?_,?_,?_⟩
  · intro i
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro x hx
    exact (norm_le_pi_norm x i).trans_eq hx
  · intro y b hb h
    exact (pi_norm_le_iff_of_nonneg hb).mpr (fun i => by rw [Real.norm_eq_abs]; exact h i)
  intro i x hx
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  have h := (pi_norm_le_iff_of_nonneg zero_le_one).mp hx
  let p (r : ℝ) (j : I) := if j = i then r else x j
  have hp (r) (hr : |r| = 1) : p r ∈ convexHull ℝ (saturated (f i)) := by
    apply subset_convexHull
    refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_,?_⟩
    · intro j
      by_cases hj : j = i
      · simp [p,hj,Real.norm_eq_abs,hr]
      simpa [p,hj] using h j
    change |p r i| = 1
    simp [p,hr]
  have hi := h i
  rw [Real.norm_eq_abs,abs_le] at hi
  have he : ((1+x i)/2) • p 1 + ((1-x i)/2) • p (-1) = x := by
    ext j
    by_cases hj : j = i <;> simp [p,hj] <;> ring
  rw [← he]
  exact convex_convexHull ℝ _ (hp 1 (by norm_num)) (hp (-1) (by norm_num))
    (by linarith) (by linarith) (by ring)

abbrev Y := Diamond (Diamond (Fin 5 → ℝ))

def pt (a b : ℝ) (w : Fin 5 → ℝ) : Y := toLp 1 (a,toLp 1 (b,w))

theorem norm_pt (a b : ℝ) (w : Fin 5 → ℝ) :
    ‖pt a b w‖ = |a| + |b| + ‖w‖ := by
  simp only [pt,prod_norm_eq_of_L1,toLp_fst,toLp_snd,Real.norm_eq_abs,add_assoc]

def q (i : Fin 5) : StrongDual ℝ Y :=
  { toFun := fun x =>
      (if i = 0 then (0:ℝ) else if i = 1 then 29/40 else if i = 2 then -29/40 else if i = 3 then 14/15 else -14/15) * x.fst +
      (if i = 0 then (59/28:ℝ) else if i = 1 ∨ i = 2 then 58/33 else 15/11) * x.snd.fst + x.snd.snd i
    map_add' := by intro x y; simp only [add_fst,add_snd,Pi.add_apply]; ring
    map_smul' := by intro x y; simp only [smul_fst,smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring
    cont := by fun_prop }

theorem q0 (a b : ℝ) (w : Fin 5 → ℝ) :
    q 0 (pt a b w) = 59/28 * b + w 0 := by
  change (0:ℝ) * a + 59/28 * b + w 0 = _
  ring

theorem q1 (a b : ℝ) (w : Fin 5 → ℝ) :
    q 1 (pt a b w) = 29/40 * a + 58/33 * b + w 1 := rfl

theorem q2 (a b : ℝ) (w : Fin 5 → ℝ) :
    q 2 (pt a b w) = -29/40 * a + 58/33 * b + w 2 := rfl

theorem q3 (a b : ℝ) (w : Fin 5 → ℝ) :
    q 3 (pt a b w) = 14/15 * a + 15/11 * b + w 3 := rfl

theorem q4 (a b : ℝ) (w : Fin 5 → ℝ) :
    q 4 (pt a b w) = -14/15 * a + 15/11 * b + w 4 := rfl

def signs (i : Fin 5) : ℝ := if i = 0 then 0 else if i = 1 ∨ i = 3 then -1 else 1

theorem signs0 : signs 0 = 0 := rfl
theorem signs1 : signs 1 = -1 := rfl
theorem signs2 : signs 2 = 1 := rfl

theorem signs3 : signs 3 = -1 := rfl
theorem signs4 : signs 4 = 1 := rfl

theorem norm_signs : ‖signs‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    unfold signs
    split_ifs <;> norm_num
  simpa [signs] using norm_le_pi_norm signs 1

def shift : Y →L[ℝ] Y :=
  { toFun := fun x => pt 0 (28/59 * x.fst) ((28/59 * x.snd.fst) • signs)
    map_add' := by
      intro x y
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [pt]
      apply WithLp.ofLp_injective
      simp [pt,mul_add,add_smul]
    map_smul' := by
      intro r x
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [pt]
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [pt]; ring
      simp [pt,smul_smul,mul_left_comm]
    cont := by unfold pt; fun_prop }

theorem shift_pt (a b : ℝ) (w : Fin 5 → ℝ) :
    shift (pt a b w) = pt 0 (28/59 * a) ((28/59 * b) • signs) := rfl

theorem cube_image (w : Fin 5 → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    ∃ x : Y, ‖x‖ ≤ 1 ∧ ∀ i, q i x = w i := by
  refine ⟨pt 0 0 w,?_,?_⟩
  · rw [norm_pt,abs_zero,zero_add,zero_add]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by simpa [Real.norm_eq_abs])
  intro i
  fin_cases i <;> simp [q0,q1,q2,q3,q4]

theorem shift_base {x : Y} (hx : ‖x‖ ≤ 1) : ‖shift x‖ ≤ 28/59 := by
  have h (a b : ℝ) (w : Fin 5 → ℝ) (hw : ‖pt a b w‖ ≤ 1) :
      ‖shift (pt a b w)‖ ≤ 28/59 := by
    rw [norm_pt] at hw
    rw [shift_pt,norm_pt,abs_zero,zero_add,abs_mul,norm_smul,Real.norm_eq_abs,abs_mul,norm_signs]
    norm_num
    linarith [norm_nonneg w]
  exact h x.fst x.snd.fst x.snd.snd hx

theorem shift_image {x : Y} (hx : ‖x‖ ≤ 1) (i : Fin 5) : |q i (shift x)| ≤ 1 := by
  let a := x.fst
  let b := x.snd.fst
  let w := x.snd.snd
  change ‖pt a b w‖ ≤ 1 at hx
  rw [norm_pt] at hx
  change |q i (shift (pt a b w))| ≤ 1
  have ha := abs_le.mp (le_refl |a|)
  have hb := abs_le.mp (le_refl |b|)
  rw [shift_pt,abs_le]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    simp only [q0,q1,q2,q3,q4,Pi.smul_apply,smul_eq_mul,signs0,signs1,signs2,signs3,signs4] <;>
    constructor <;> linarith [norm_nonneg w]

theorem robust_active (i : Fin 5) (x : Y) (hx : ‖x‖ ≤ 1) (hq : ∀ j, |q j x| ≤ 1 + 1/50000)
    (he : 1 - 1/50000 ≤ |q i x|) : |q i (shift x)| ≤ 28/59 := by
  let a := x.fst
  let b := x.snd.fst
  let w := x.snd.snd
  change ‖pt a b w‖ ≤ 1 at hx
  change ∀ j, |q j (pt a b w)| ≤ 1 + 1/50000 at hq
  change 1 - 1/50000 ≤ |q i (pt a b w)| at he
  change |q i (shift (pt a b w))| ≤ 28/59
  rw [norm_pt] at hx
  have ha := abs_le.mp (le_refl |a|)
  have hb := abs_le.mp (le_refl |b|)
  have hc (j) : -‖w‖ ≤ w j ∧ w j ≤ ‖w‖ :=
    abs_le.mp (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w j)
  have hz := abs_le.mp (hq 0)
  rw [q0] at hz
  have hp := abs_le.mp (hq 1)
  have hn := abs_le.mp (hq 2)
  rw [q1] at hp
  rw [q2] at hn
  obtain ⟨c₀,d₀⟩ := hc 0
  obtain ⟨c₁,d₁⟩ := hc 1
  obtain ⟨c₂,d₂⟩ := hc 2
  obtain ⟨c₃,d₃⟩ := hc 3
  obtain ⟨c₄,d₄⟩ := hc 4
  have hp' := abs_le.mp (hq 3)
  have hn' := abs_le.mp (hq 4)
  rw [q3] at hp'
  rw [q4] at hn'
  rw [shift_pt,abs_le]
  rw [le_abs] at he
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    simp only [q0,q1,q2,q3,q4,Pi.smul_apply,smul_eq_mul,signs0,signs1,signs2,signs3,signs4] at he ⊢ <;>
    rcases he with he | he <;> constructor <;> linarith [norm_nonneg w]


theorem norm_one_witness :
    ∃ y : Y, ‖y‖ ≤ 1 ∧ (∀ i, |q i y| ≤ 1) ∧ ∃ j, |q j (shift y)| = 1 := by
  refine ⟨pt 1 0 0,?_,?_,0,?_⟩
  · norm_num [norm_pt]
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [q0,q1,q2,q3,q4]
  norm_num [shift_pt,q0,signs]

theorem active (i : Fin 5) (x : Y) (hx : ‖x‖ ≤ 1) (hq : ∀ j, |q j x| ≤ 1)
    (he : |q i x| = 1) : |q i (shift x)| ≤ 28/59 :=
  robust_active i x hx (fun j => (hq j).trans (by norm_num)) (by rw [he]; norm_num)

theorem index_interval : 9/20 ≤ index (SeqGraph q) ∧ index (SeqGraph q) ≤ 28/59 :=
  transfer_interval q shift (by norm_num) (by norm_num)
    (finite_cube_faces (Fin 5)).diamond.diamond cube_image shift_base shift_image active norm_one_witness

theorem shift_cube (x : Y) : shift (shift (shift x)) = 0 := by
  change shift (shift (shift (pt x.fst x.snd.fst x.snd.snd))) = 0
  rw [shift_pt,shift_pt,shift_pt]
  simp [pt]

theorem exact_radius : radius (transfer q shift) = 28/59 := by
  refine le_antisymm (transfer_radius q shift (by norm_num) shift_base active) ?_
  obtain ⟨J,f,_,hf,hn,hh⟩ := (finite_cube_faces (Fin 5)).diamond.diamond
  let y := pt 1 0 0
  have hy : ‖C q y‖ ≤ 1 := by
    apply (norming q _ _).mpr
    refine ⟨by rw [R_C,norm_pt]; norm_num,?_⟩
    intro i
    rw [Q_apply,LC]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [y,q0,q1,q2,q3,q4]
  have hv : ‖((R q).comp (transfer q shift)) (C q y)‖ = 28/59 := by
    change ‖R q (C q (shift (pt 1 0 0)))‖ = 28/59
    rw [R_C,shift_pt,norm_pt]
    norm_num
  rw [← hv]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans (base q f hf hn hh _))

theorem nilpotent_witness :
    ∃ T : SeqGraph q →L[ℝ] SeqGraph q,
      ‖T‖ = 1 ∧ radius T = 28/59 ∧ ∀ x, T (T (T x)) = 0 := by
  refine ⟨transfer q shift,transfer_norm q shift (r := 28/59)
    (by norm_num) shift_base shift_image norm_one_witness,exact_radius,?_⟩
  intro x
  change C q (shift (shift (shift (L q x)))) = 0
  rw [shift_cube,map_zero]

theorem five_constraints :
    Nonempty (CompleteSpace (SeqGraph q)) ∧
    Norming (R q) (Q q) ∧ CubeApprox (Q q) ∧
    (∀ T : SeqGraph q →L[ℝ] SeqGraph q, ‖(R q).comp T‖ ≤ radius T) ∧
    9/20 ≤ index (SeqGraph q) ∧ index (SeqGraph q) ≤ 28/59 := by
  obtain ⟨J,f,_,hf,hn,hh⟩ := (finite_cube_faces (Fin 5)).diamond.diamond
  exact ⟨⟨inferInstance⟩,norming q,cube q cube_image,base q f hf hn hh,index_interval⟩

#print axioms robust_active
#print axioms index_interval
#print axioms nilpotent_witness
#print axioms five_constraints
end Winter.Numerical.Five

