import NumericalFive
import NumericalGrid

/-!
A shift with a signed permutation on the cube. Two support inequalities per row suffice for the
numerical-radius bound. The cube may have any positive finite dimension.
-/
noncomputable section
open WithLp Set
namespace Winter.Numerical.Fourth
open SeqGraph

structure Row where
  m : ℝ
  b : ℝ
  h : ℝ
  d : ℝ
  s : ℝ

def Bound (u v w c : ℝ) : Prop := |u| ≤ c ∧ |v| ≤ c ∧ |w| ≤ c

def Valid (p : Row) (B : ℝ) : Prop :=
  |p.s| = 1 ∧ |p.m| ≤ 1 ∧ |p.d| ≤ 1 ∧ Bound p.b p.h p.d B

/-- Support for the two possible signs of the output on the positive face. -/
def Support (p q : Row) (s a l : ℝ) : Prop :=
  s = p.s ∧ |s| = 1 ∧ 0 ≤ a ∧ 0 ≤ l ∧
    Bound (s*p.b+a*p.m) (s*p.h+a*p.b) (s*p.d+a*p.h) (1+a) ∧
    Bound (-s*p.b-q.m+l*p.m) (-s*p.h-q.b+l*p.b) (-s*p.d-q.h+l*p.h) l

theorem Bound.apply {u v w c : ℝ} (h : Bound u v w c) (x y z : ℝ) :
    u*x+v*y+w*z ≤ c*(|x|+|y|+|z|) := by
  have aux {t : ℝ} (ht : |t| ≤ c) (r : ℝ) : t*r ≤ c*|r| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (aux h.1 x) (aux h.2.1 y)) (aux h.2.2 z)

theorem Bound.abs_apply {u v w c : ℝ} (h : Bound u v w c) (x y z : ℝ) :
    |u*x+v*y+w*z| ≤ c*(|x|+|y|+|z|) := by
  refine abs_le.mpr ⟨?_,h.apply x y z⟩
  have h' := h.apply (-x) (-y) (-z)
  rw [abs_neg,abs_neg,abs_neg] at h'
  linarith

theorem Support.apply {p q : Row} {s a l : ℝ} (h : Support p q s a l)
    {x y z u v t : ℝ} (hn : |x|+|y|+|z|+t ≤ 1) (hu : u ≤ t) (hv : -v ≤ t)
    (hp : p.m*x+p.b*y+p.h*z+u = 1) (hq : q.m*x+q.b*y+q.h*z+v ≤ 1) :
    |p.b*x+p.h*y+p.d*z-p.s*v| ≤ 1 := by
  obtain ⟨rfl,hs,ha,hl,h₁,h₂⟩ := h
  have hs' : p.s*p.s = 1 := by
    rw [← sq,← sq_abs,hs,one_pow]
  rw [← one_mul |p.b*x+p.h*y+p.d*z-p.s*v|,← hs,← abs_mul,hs,
    mul_sub,← mul_assoc,hs',one_mul]
  apply abs_le.mpr
  constructor
  · linarith only [h₂.apply x y z, mul_le_mul_of_nonneg_left hn hl,
      mul_le_mul_of_nonneg_left hu hl,congrArg (l * ·) hp,hq]
  linarith only [h₁.apply x y z,mul_le_mul_of_nonneg_left hn (show 0 ≤ 1+a by positivity),
      mul_le_mul_of_nonneg_left hu ha,congrArg (a * ·) hp,hv]

abbrev Y (I : Type) := Diamond (Diamond (Diamond (I → ℝ)))
variable {I : Type} [Fintype I]

def pt (x y z : ℝ) (w : I → ℝ) : Y I := toLp 1 (x,toLp 1 (y,toLp 1 (z,w)))

theorem norm_pt (x y z : ℝ) (w : I → ℝ) :
    ‖pt x y z w‖ = |x| + |y| + |z| + ‖w‖ := by
  simp only [pt,prod_norm_eq_of_L1,toLp_fst,toLp_snd,Real.norm_eq_abs,add_assoc]

variable (p : I → Row)

def q (i : I) : StrongDual ℝ (Y I) :=
  { toFun := fun x => (p i).m * x.fst + (p i).b * x.snd.fst +
        (p i).h * x.snd.snd.fst + x.snd.snd.snd i
    map_add' := by intro x y; simp only [add_fst,add_snd,Pi.add_apply]; ring
    map_smul' := by
      intro c x
      simp only [smul_fst,smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      ring
    cont := by fun_prop }

omit [Fintype I] in
theorem q_pt (i : I) (x y z : ℝ) (w : I → ℝ) :
    q p i (pt x y z w) = (p i).m*x+(p i).b*y+(p i).h*z+w i := rfl

variable (j : I → I)

def S : Y I →L[ℝ] Y I :=
  { toFun := fun x => pt 0 x.fst x.snd.fst
      (fun i => (p i).d*x.snd.snd.fst - (p i).s*x.snd.snd.snd (j i))
    map_add' := by
      intro x y
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [pt]
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [pt]
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [pt]
      ext i
      simp [pt]
      ring
    map_smul' := by
      intro r x
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [pt]
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [pt]
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [pt]
      ext i
      simp [pt]
      ring
    cont := by unfold pt; fun_prop }

omit [Fintype I] in
theorem S_pt (x y z : ℝ) (w : I → ℝ) :
    S p j (pt x y z w) = pt 0 x y (fun i => (p i).d*z - (p i).s*w (j i)) := rfl

omit [Fintype I] in
theorem q_S (i : I) (x y z : ℝ) (w : I → ℝ) :
    q p i (S p j (pt x y z w)) = (p i).b*x+(p i).h*y+(p i).d*z-(p i).s*w (j i) := by
  rw [S_pt,q_pt]
  ring

theorem cube_image (w : I → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    ∃ y : Y I, ‖y‖ ≤ 1 ∧ ∀ i, q p i y = w i := by
  refine ⟨pt 0 0 0 w,?_,fun i => by simp [q_pt]⟩
  rw [norm_pt,abs_zero,zero_add,zero_add,zero_add]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by simpa [Real.norm_eq_abs])

theorem coord_le (w : I → ℝ) (i : I) : |w i| ≤ ‖w‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm _ _

variable {B : ℝ}

theorem contraction (h : ∀ i, Valid (p i) B) {u : Y I} (hu : ‖u‖ ≤ 1) :
    ‖S p j u‖ ≤ 1 := by
  let x := u.fst
  let y := u.snd.fst
  let z := u.snd.snd.fst
  let w := u.snd.snd.snd
  change ‖pt x y z w‖ ≤ 1 at hu
  change ‖S p j (pt x y z w)‖ ≤ 1
  rw [norm_pt] at hu
  rw [S_pt,norm_pt,abs_zero,zero_add]
  refine le_trans ?_ hu
  rw [add_assoc (|x|+|y|)]
  apply add_le_add le_rfl
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ |z|+‖w‖)).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,(h i).1,one_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (h i).2.2.1) (coord_le _ _)

theorem image_le (hb : 1 ≤ B) (h : ∀ i, Valid (p i) B) {u : Y I} (hu : ‖u‖ ≤ 1)
    (i : I) : |q p i (S p j u)| ≤ B := by
  let x := u.fst
  let y := u.snd.fst
  let z := u.snd.snd.fst
  let w := u.snd.snd.snd
  change ‖pt x y z w‖ ≤ 1 at hu
  change |q p i (S p j (pt x y z w))| ≤ B
  rw [norm_pt] at hu
  rw [q_S]
  apply (abs_sub _ _).trans
  rw [abs_mul,(h i).1,one_mul]
  linarith only [(h i).2.2.2.abs_apply x y z, coord_le w (j i),
    mul_le_mul_of_nonneg_right hb (norm_nonneg w),
    mul_le_mul_of_nonneg_left hu (zero_le_one.trans hb)]

theorem active_pos {i : I} {a l : ℝ}
    (h : Support (p i) (p (j i)) (p i).s a l)
    (u : Y I) (hu : ‖u‖ ≤ 1) (hq : ∀ k, |q p k u| ≤ 1) (he : q p i u = 1) :
    |q p i (S p j u)| ≤ 1 := by
  let x := u.fst
  let y := u.snd.fst
  let z := u.snd.snd.fst
  let w := u.snd.snd.snd
  change ‖pt x y z w‖ ≤ 1 at hu
  change |q p i (S p j (pt x y z w))| ≤ 1
  rw [norm_pt] at hu
  rw [q_S]
  exact h.apply hu (le_trans (le_abs_self _) (coord_le w i))
    (le_trans (neg_le_abs _) (coord_le w (j i))) he (abs_le.mp (hq (j i))).2

theorem active (h : ∀ i, ∃ a l, Support (p i) (p (j i)) (p i).s a l)
    (i : I) (u : Y I) (hu : ‖u‖ ≤ 1) (hq : ∀ k, |q p k u| ≤ 1) (he : |q p i u| = 1) :
    |q p i (S p j u)| ≤ 1 := by
  obtain ⟨a,l,hi⟩ := h i
  rcases (abs_eq zero_le_one).mp he with hh|hh
  · exact active_pos p j hi u hu hq hh
  simpa only [map_neg,abs_neg] using active_pos p j hi (-u) (by simpa using hu)
    (fun k => by simpa only [map_neg,abs_neg] using hq k) (by rw [map_neg,hh,neg_neg])

def shift (B : ℝ) := B⁻¹ • S p j

theorem shift_base (hb : 1 ≤ B) (h : ∀ i, Valid (p i) B) {u : Y I} (hu : ‖u‖ ≤ 1) :
    ‖shift p j B u‖ ≤ B⁻¹ := by
  have hp : 0 < B := zero_lt_one.trans_le hb
  rw [shift,smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (contraction p j h hu)

theorem shift_image (hb : 1 ≤ B) (h : ∀ i, Valid (p i) B) {u : Y I} (hu : ‖u‖ ≤ 1)
    (i : I) : |q p i (shift p j B u)| ≤ 1 := by
  have hp : 0 < B := zero_lt_one.trans_le hb
  rw [shift,smul_apply,map_smul,smul_eq_mul,abs_mul,abs_of_pos (by positivity)]
  exact (inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact image_le p j hb h hu i)

theorem shift_active (hb : 1 ≤ B) (h : ∀ i, ∃ a l, Support (p i) (p (j i)) (p i).s a l)
    (i : I) (u : Y I) (hu : ‖u‖ ≤ 1) (hq : ∀ k, |q p k u| ≤ 1) (he : |q p i u| = 1) :
    |q p i (shift p j B u)| ≤ B⁻¹ := by
  have hp : 0 < B := zero_lt_one.trans_le hb
  rw [shift,smul_apply,map_smul,smul_eq_mul,abs_mul,abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (active p j h i u hu hq he)

theorem witness (hb : 1 ≤ B) (h : ∀ i, Valid (p i) B) (he : ∃ i, (p i).b = B) :
    ∃ y : Y I, ‖y‖ ≤ 1 ∧ (∀ i, |q p i y| ≤ 1) ∧ ∃ i, |q p i (shift p j B y)| = 1 := by
  obtain ⟨i,hi⟩ := he
  have hp : 0 < B := zero_lt_one.trans_le hb
  refine ⟨pt 1 0 0 0, by norm_num [norm_pt],?_,i,?_⟩
  · intro k
    simpa [q_pt] using (h k).2.1
  rw [shift,smul_apply,map_smul,smul_eq_mul,q_S,hi]
  simp [inv_mul_cancel₀ hp.ne']

/-- The radius equals the base norm, witnessed at the first coordinate. -/
theorem operator [Nonempty I] (hb : 1 ≤ B) (h : ∀ i, Valid (p i) B) (he : ∃ i, (p i).b = B)
    (hc : ∀ i, ∃ a l, Support (p i) (p (j i)) (p i).s a l) :
    ‖transfer (q p) (shift p j B)‖ = 1 ∧ radius (transfer (q p) (shift p j B)) = B⁻¹ := by
  have hp : 0 < B := zero_lt_one.trans_le hb
  refine ⟨transfer_norm (q p) (shift p j B) (r := B⁻¹) (inv_le_one_of_one_le₀ hb)
    (shift_base p j hb h) (shift_image p j hb h) (witness p j hb h he),
    le_antisymm (transfer_radius (q p) _ (by positivity) (shift_base p j hb h)
      (shift_active p j hb hc)) ?_⟩
  obtain ⟨J,f,_,hf,hn,hh⟩ := (Five.finite_cube_faces I).diamond.diamond.diamond
  let y : Y I := pt 1 0 0 0
  have hy : ‖C (q p) y‖ ≤ 1 := by
    apply (norming (q p) _ _).mpr
    refine ⟨by rw [R_C]; norm_num [y,norm_pt],?_⟩
    intro i
    rw [Q_apply,LC]
    simpa [y,q_pt] using (h i).2.1
  have hv : ‖((R (q p)).comp (transfer (q p) (shift p j B))) (C (q p) y)‖ = B⁻¹ := by
    change ‖R (q p) (C (q p) (shift p j B (pt 1 0 0 0)))‖ = B⁻¹
    rw [R_C,shift,smul_apply,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity),S_pt,norm_pt]
    simp
  rw [← hv]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans (base _ f hf hn hh _))

/-- The finite certificate produces an honest real Banach space. -/
theorem estimate [Nonempty I] (hb : 1 ≤ B) (h : ∀ i, Valid (p i) B) (he : ∃ i, (p i).b = B)
    (hc : ∀ i, ∃ a l, Support (p i) (p (j i)) (p i).s a l) :
    Nonempty (CompleteSpace (SeqGraph (q p))) ∧ Norming (R (q p)) (Q (q p)) ∧
    CubeApprox (Q (q p)) ∧
    (∀ T : SeqGraph (q p) →L[ℝ] SeqGraph (q p), ‖(R (q p)).comp T‖ ≤ radius T) ∧
    25000/53021 ≤ index (SeqGraph (q p)) ∧ index (SeqGraph (q p)) ≤ B⁻¹ := by
  obtain ⟨J,f,_,hf,hn,hh⟩ := (Five.finite_cube_faces I).diamond.diamond.diamond
  obtain ⟨ht,hv⟩ := operator p j hb h he hc
  have hR := base (q p) f hf hn hh
  have hq := cube (q p) (cube_image p)
  exact ⟨⟨inferInstance⟩,norming (q p),hq,hR,envelope_bound (norming _) hq hR,
    (index_le _ ht).trans_eq hv⟩

#print axioms operator
#print axioms estimate
end Winter.Numerical.Fourth
