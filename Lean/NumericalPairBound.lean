import NumericalPairCertificate

/-!
A lower bound with two observations. The estimate applies to general
real normed spaces under the stated base inequality.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace Winter.Numerical.Pair
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : X →L[ℝ] Y} {f g : StrongDual ℝ X} {T : X →L[ℝ] X} {x z : X}

theorem impossible (h : Model R f g) (ht : radius T ≤ 1) (hx : ‖x‖ ≤ 1)
    (hR : ‖R.comp T‖ ≤ 1) (hT : ‖T‖ ≤ 1+9/8)
    (hf : f (T x) = 1+alpha) (hg : 0 ≤ g (T x)) (hg' : g (T x) ≤ 1+alpha)
    (hn : g x ≤ 0) : False := by
  obtain ⟨hm,_,hn',hb,hc⟩ := compatibility h ht hx hR hT
    (show 111684/100000 ≤ alpha by norm_num [alpha]) (by norm_num [alpha]) hf
    (show g (T x) = 1+(g (T x)-1) by ring) hg (by linarith) rfl
    (show g x = -(-g x) by ring) (by linarith)
    (show 24/100 ≤ tau by norm_num [tau]) (by norm_num [tau])
  exact (certificate hm hn' (by unfold alpha at *; linarith)).not_ge hc

theorem principal (h : Model R f g) (ht : radius T ≤ 1) (hx : ‖x‖ ≤ 1)
    (hR : ‖R.comp T‖ ≤ 1) (hT : ‖T‖ ≤ 1+9/8)
    (hg : 0 ≤ g (T x)) (hfg : g (T x) ≤ f (T x)) :
    f (T x) ≤ 1+alpha := by
  by_contra! hbad
  let a := (1+alpha)/(f (T x))
  have h₁ : 0 < 1+alpha := by norm_num [alpha]
  have hp : 0 < f (T x) := h₁.trans hbad
  have h₂ : 0 < a := div_pos h₁ hp
  have h₃ : a ≤ 1 := (div_le_one hp).mpr hbad.le
  let y := a • x
  have hy : ‖y‖ ≤ 1 := by
    unfold y
    rw [norm_smul_of_nonneg h₂.le]
    exact mul_le_one₀ h₃ (norm_nonneg _) hx
  have hyf : f (T y) = 1+alpha := by
    unfold y
    rw [map_smul,map_smul,smul_eq_mul]
    exact div_mul_cancel₀ _ hp.ne'
  have hyg : 0 ≤ g (T y) := by
    unfold y
    rw [map_smul,map_smul,smul_eq_mul]
    exact mul_nonneg h₂.le hg
  have hyg' : g (T y) ≤ 1+alpha := by
    rw [← hyf]
    unfold y
    rw [map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hfg h₂.le
  rcases le_total (g y) 0 with he|he
  · exact impossible h ht hy hR hT hyf hyg hyg' he
  have hneg : radius (-T) ≤ 1 := by
    apply Real.sSup_le _ zero_le_one
    rintro _ ⟨u,p,hu,hp,he,rfl⟩
    simpa using (value_le T hu hp he).trans ht
  have hcomp : R.comp (-T) = -(R.comp T) := by ext u; simp
  exact impossible h hneg (x := -y) (by simpa) (by rwa [hcomp,norm_neg])
    (by simpa) (by simpa) (by simpa) (by simpa) (by simpa)

variable {q : Fin 2 → StrongDual ℝ X}

theorem orient (hn : Norming R q) (ha : CubeApprox q) (u : X) :
    ∃ f g : StrongDual ℝ X, Model R f g ∧ f u = |q 0 u| ∧ g u = |q 1 u| := by
  let s (i : Fin 2) : ℝ := if 0 ≤ q i u then 1 else -1
  have hs (i) : |s i| = 1 := by unfold s; split <;> norm_num
  have hq (i) : (s i • q i) u = |q i u| := by
    rw [smul_apply,smul_eq_mul]
    unfold s
    split
    · rw [one_mul,abs_of_nonneg (by assumption)]
    rw [neg_one_mul,abs_of_neg (by linarith)]
  refine ⟨s 0 • q 0,s 1 • q 1,?_,hq 0,hq 1⟩
  constructor
  · intro x c
    rw [hn,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,hs,hs,one_mul,one_mul]
    constructor
    · exact fun h => ⟨h.1,h.2 0,h.2 1⟩
    rintro ⟨hr,h₀,h₁⟩
    refine ⟨hr,fun i => ?_⟩
    fin_cases i <;> assumption
  intro ε hε
  let v (i : Fin 2) := if i = 0 then s i else -s i
  have hv (i : Fin 2) : |v i| ≤ 1 := by unfold v; split <;> simp [hs]
  obtain ⟨x,hx,h'⟩ := ha v hv ε hε
  have hh (i) : |s i*q i x-s i*v i| ≤ ε := by
    rw [← mul_sub,abs_mul,hs,one_mul]
    exact h' _
  have h₀ := abs_le.mp (hh 0)
  have h₁ := abs_le.mp (hh 1)
  have sq (i) : s i*s i = 1 := by rw [← sq,← sq_abs,hs,one_pow]
  simp only [v,if_true,if_neg (show (1:Fin 2) ≠ 0 by decide),mul_neg,sq] at h₀ h₁
  refine ⟨x,hx,?_,?_⟩ <;> rw [smul_apply,smul_eq_mul] <;> linarith

theorem normalized (hn : Norming R q) (ha : CubeApprox q) (ht : radius T ≤ 1)
    (hR : ‖R.comp T‖ ≤ 1) (hT : ‖T‖ ≤ 1+9/8) :
    ‖T‖ ≤ 1+alpha := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num [alpha])
  intro x hx
  obtain ⟨f,g,h,hf,hg⟩ := orient hn ha (T x)
  apply (hn _ _).mpr
  constructor
  · exact ((R.comp T).le_opNorm x).trans
      (by rw [hx,mul_one]; exact hR.trans (by norm_num [alpha]))
  have h₀ : 0 ≤ f (T x) := hf.symm ▸ abs_nonneg _
  have h₁ : 0 ≤ g (T x) := hg.symm ▸ abs_nonneg _
  have hfg : f (T x) ≤ 1+alpha ∧ g (T x) ≤ 1+alpha := by
    rcases le_total (g (T x)) (f (T x)) with hw|hw
    · have hb := principal h ht hx.le hR hT h₁ hw
      exact ⟨hb,hw.trans hb⟩
    have hb := principal h.swap ht hx.le hR hT h₀ hw
    exact ⟨hw.trans hb,hb⟩
  rw [hf,hg] at hfg
  intro i
  fin_cases i
  · exact hfg.1
  exact hfg.2

theorem lower_radius (hn : Norming R q) (ha : CubeApprox q)
    (hR : ‖R.comp T‖ ≤ radius T) (hT : ‖T‖ = 1)
    :
    1/(1+alpha) ≤ radius T := by
  have hv' : 0 < alpha := by norm_num [alpha]
  have hK : alpha < 9/8 := by norm_num [alpha]
  by_contra! h
  rw [lt_div_iff₀ (by positivity)] at h
  let e := min ((9/8)-alpha) (1-radius T*(1+alpha))
  have he : 0 < e := lt_min (sub_pos.mpr hK) (sub_pos.mpr h)
  let c := 1+alpha+e
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1+(9/8) := by unfold c; linarith only [show e ≤ (9/8)-alpha from min_le_left _ _]
  have hrad : c*radius T ≤ 1 := by
    have hh := mul_le_of_le_one_right he.le ((radius_le T).trans_eq hT)
    unfold c
    linarith only [hh,show e ≤ 1-radius T*(1+alpha) from min_le_right _ _]
  let S := c • T
  have hs : radius S ≤ 1 := by
    apply Real.sSup_le _ zero_le_one
    rintro _ ⟨x,f,hx,hf,hfx,rfl⟩
    change |f (c • T x)| ≤ _
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left (value_le T hx hf hfx) hc.le).trans hrad
  have hb : ‖R.comp S‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro x hx
    change ‖R (c • T x)‖ ≤ _
    rw [map_smul,norm_smul_of_nonneg hc.le]
    exact (mul_le_mul_of_nonneg_left (((R.comp T).le_opNorm x).trans
      (by rw [hx,mul_one]; exact hR)) hc.le).trans hrad
  have heq : ‖S‖ = c := by unfold S; rw [norm_smul_of_nonneg hc.le T,hT,mul_one]
  have hh := normalized hn ha hs hb (heq.trans_le hc')
  rw [heq] at hh
  unfold c at hh
  linarith


theorem lower_index_pair [Nontrivial X] (hn : Norming R q) (ha : CubeApprox q)
    (hR : ∀ T : X →L[ℝ] X, ‖R.comp T‖ ≤ radius T) :
    1000000000000000/2116840251653243 ≤ index X := by
  have hh : 1000000000000000/2116840251653243 = 1/(1+alpha) := by norm_num [alpha]
  rw [hh]
  exact lower_index fun T hT => lower_radius hn ha (hR T) hT

#print axioms normalized
#print axioms lower_radius
#print axioms lower_index_pair
end Winter.Numerical.Pair
