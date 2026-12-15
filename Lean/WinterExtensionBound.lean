import WinterFrameBudget
import WinterPropagation

/-! The dimension bound for centered affine extensions on two-level polytopes. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {F S T : Finset L}

def CenteredLift (A : Cloud L) (S F : Finset L) (u : Func L) (k : ℝ) : Prop :=
  ∃ v ∈ A.V, (∀ z ∈ F, v z = 2 * u z - 1) ∧ ∀ z ∈ S, |v z| ≤ k

private theorem balance {a b k : ℝ} (hk : 1 ≤ k) (hs : a + b ≤ 2*k) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 1 + 2*t*(a-1) ≤ k ∧ 1 + 2*(1-t)*(b-1) ≤ k := by
  by_cases ha : a ≤ 1
  · exact ⟨1,le_of_lt zero_lt_one,le_rfl,by linarith,by linarith⟩
  by_cases hb : b ≤ 1
  · exact ⟨0,le_rfl,le_of_lt zero_lt_one,by linarith,by linarith⟩
  have hp : 0 < a+b-2 := by linarith
  have h : 2*(b-1)*(a-1) ≤ (k-1)*(a+b-2) := by
    nlinarith [sq_nonneg (a-b),mul_le_mul_of_nonneg_right hs hp.le]
  refine ⟨(b-1)/(a+b-2),div_nonneg (by linarith) hp.le,
    (div_le_iff₀ hp).mpr (by linarith),?_,?_⟩ <;> field_simp <;> linarith

theorem Hits.centered (h : A.Hits S F T) (ht : A.TwoLevel S) (hf : A.Ex F S)
    {u : Func L} (hu : u ∈ A.V) (he : Effect F u) {k : ℝ} (hk : 1 ≤ k)
    (hc : (T.card : ℝ) ≤ 2*k) : A.CenteredLift S F u k := by
  obtain ⟨v,hv,hv0,hv1⟩ := h.extend ht hf u hu (fun i hi => (he i hi).1)
  obtain ⟨w,hw,hw0,hw1⟩ := h.extend ht hf (1-u) (A.V.sub_mem A.unit hu)
    (fun i hi => sub_nonneg.mpr (he i hi).2)
  have hs : (∑ i ∈ T, u i) + (∑ i ∈ T, (1-u) i) ≤ 2*k := by
    rw [← Finset.sum_add_distrib]
    simpa using hc
  obtain ⟨t,ht0,ht1,ha,hb⟩ := balance hk hs
  let g := t • ((2:ℝ) • v - 1) + (1-t) • (1 - (2:ℝ) • w)
  have hg : g ∈ A.V := A.V.add_mem
    (A.V.smul_mem _ (A.V.sub_mem (A.V.smul_mem _ hv) A.unit))
    (A.V.smul_mem _ (A.V.sub_mem A.unit (A.V.smul_mem _ hw)))
  have val (i) : g i = t * (2*v i-1) + (1-t) * (1-2*w i) := rfl
  refine ⟨g,hg,?_,?_⟩
  · intro i hi
    rw [val,hv0 i hi,hw0 i hi,Pi.sub_apply,Pi.one_apply]
    ring
  intro i hi
  rw [val,abs_le]
  have hp := sub_nonneg.mpr ht1
  obtain ⟨a,b⟩ := hv1 i hi
  obtain ⟨c,d⟩ := hw1 i hi
  constructor
  · linarith [mul_nonneg ht0 a,mul_le_mul_of_nonneg_left d hp]
  linarith [mul_nonneg hp c,mul_le_mul_of_nonneg_left b ht0]

private theorem half_width (T : Finset L) (r : L → Func L) (u : Func L)
    (h : ∀ i ∈ T, 0 ≤ u i ∧ u i ≤ 1) {x y : L}
    (hx : ∀ i ∈ T, r i x = 0 ∨ r i x = 1)
    (hy : ∀ i ∈ T, r i y = 0 ∨ r i y = 1)
    (he : ∑ i ∈ T, r i x = ∑ i ∈ T, r i y) :
    (∑ i ∈ T, u i * r i x) - (∑ i ∈ T, u i * r i y) ≤ (↑(T.card / 2) : ℝ) := by
  let U := T.filter fun i => r i x = 1
  have hc : ∑ i ∈ T, r i x = (U.card : ℝ) := by
    calc
      _ = ∑ i ∈ T, if r i x = 1 then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rcases hx i hi with e|e <;> simp [e]
      _ = _ := by rw [← Finset.sum_filter]; simp [U]
  rw [← Finset.sum_sub_distrib]
  by_cases ha : U.card ≤ T.card / 2
  · refine le_trans ?_ (hc.trans_le (by exact_mod_cast ha))
    apply Finset.sum_le_sum
    intro i hi
    rcases hx i hi with e|e <;> rcases hy i hi with f|f <;>
      rw [e,f] <;> linarith [(h i hi).1,(h i hi).2]
  calc
    _ ≤ ∑ i ∈ T, (1-r i y) := by
      apply Finset.sum_le_sum
      intro i hi
      rcases hx i hi with e|e <;> rcases hy i hi with f|f <;>
        rw [e,f] <;> linarith [(h i hi).1,(h i hi).2]
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib,← he,hc]
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
      rw [sub_le_iff_le_add]
      exact_mod_cast (show T.card ≤ T.card / 2 + U.card by omega)

/-- A facet with binary delta lifts has integral overlap on its opposite
level. This supplies the floor even in odd dimensions. -/
theorem HasDeltas.centered (hd : A.HasDeltas S T) (ht : A.TwoLevel S)
    (hf : A.MaxFace F S) (h : A.Determines T F)
    {u : Func L} (hu : u ∈ A.V) (he : Effect F u) {k : ℝ} (hk : 1 ≤ k)
    (hc : (↑(T.card / 2) : ℝ) ≤ k) : A.CenteredLift S F u k := by
  obtain ⟨r,hr,hb,hd⟩ := hd
  let w := ∑ i ∈ T, r i
  let v := ∑ i ∈ T, u i • r i
  have hw : w ∈ A.V := A.V.sum_mem hr
  have hv : v ∈ A.V := A.V.sum_mem (fun i hi => A.V.smul_mem _ (hr i hi))
  have hw0 : ∀ i ∈ F, w i = (1 : Func L) i := by
    apply h.eq hw A.unit
    intro j hj
    unfold w
    rw [Finset.sum_apply,Finset.sum_congr rfl (fun i hi => hd i hi j hj)]
    simp [hj]
  have hv0 : ∀ i ∈ F, v i = u i := by
    apply h.eq hv hu
    intro j hj
    unfold v
    rw [Finset.sum_apply]
    exact (Finset.sum_eq_single_of_mem j hj (fun i hi hn => by simp [hd i hi j hj,hn])).trans
      (by simp [hd j hj j hj])
  obtain ⟨y,hy,hmin⟩ := (S \ F).exists_min_image v (Finset.sdiff_nonempty.mpr hf.2.1.2)
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨g,hg,h0,h1⟩ := ht hf
  let f := (2:ℝ) • v - (1 : Func L) - (2 * v y + k - 1) • g
  have hf' : f ∈ A.V := A.V.sub_mem (A.V.sub_mem (A.V.smul_mem _ hv) A.unit)
    (A.V.smul_mem _ hg)
  have val (i) : f i = 2*v i - 1 - (2*v y + k - 1)*g i := rfl
  have eq (i) (hi : i ∈ F) : f i = 2*u i-1 := by rw [val,h0 _ hi,hv0 _ hi]; ring
  refine ⟨f,hf',eq,?_⟩
  intro x hx
  rw [abs_le]
  by_cases hxf : x ∈ F
  · rw [eq x hxf]
    constructor <;> linarith [(he x hxf).1,(he x hxf).2]
  have hw1 := ht.equal_diff hf hx hxf hy hyf hw A.unit hw0
  simp only [w,Finset.sum_apply,Pi.one_apply,sub_self,sub_eq_zero] at hw1
  have hdif : v x - v y ≤ k := by
    simp only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact (half_width T r u (fun i hi => he _ (h.sub hi))
      (fun i hi => hb i hi _ hx) (fun i hi => hb i hi _ hy) hw1).trans hc
  rw [val,h1 _ hx hxf]
  constructor <;> linarith [hmin x (Finset.mem_sdiff.mpr ⟨hx,hxf⟩)]

theorem TwoLevel.centered_bound (ht : A.TwoLevel S) (hr : A.Reached S) (hf : A.Ex F S)
    {u : Func L} (hu : u ∈ A.V) (he : Effect F u) :
    A.CenteredLift S F u (max 1 (↑((A.rankV S - 1) / 2) : ℝ)) := by
  let k : ℝ := max 1 (↑((A.rankV S - 1) / 2) : ℝ)
  have hk : 1 ≤ k := le_max_left _ _
  have hk' : (↑((A.rankV S - 1) / 2) : ℝ) ≤ k := le_max_right _ _
  by_cases h : S ⊆ F
  · refine ⟨(2:ℝ) • u - 1,A.V.sub_mem (A.V.smul_mem _ hu) A.unit,
      fun i _ => rfl,fun i hi => ?_⟩
    change |2*u i-1| ≤ k
    rw [abs_le]
    constructor <;> linarith [(he _ (h hi)).1,(he _ (h hi)).2]
  obtain ⟨T,hT⟩ := determining_set (reached_of_ex hr hf) hf.2.1
  have help {B} (hb : A.Hits S F B) (hc : B.card + 2 ≤ A.rankV S) :
      A.CenteredLift S F u k := by
    refine hb.centered ht hf hu he hk (le_trans ?_ (mul_le_mul_of_nonneg_left hk' (by norm_num)))
    exact_mod_cast (show B.card ≤ 2*((A.rankV S - 1) / 2) by omega)
  have hs := hf.rank_strict h
  by_cases hcard : A.rankV F + 2 ≤ A.rankV S
  · exact help (hT.hits hf.1) (by rwa [hT.size])
  obtain ⟨J,hJ,hfj⟩ := A.over hf ⟨hf.1,h⟩
  have heq : F = J := by
    by_contra hn
    have hlt := (hf.restrict hfj hJ.1.1).rank_strict (fun e => hn (Finset.Subset.antisymm hfj e))
    have := rank_facet hJ
    omega
  subst J
  rcases hT.alternative hf.1 with ⟨B,hb,hb'⟩ | hδ
  · exact help hb (by omega)
  exact hδ.centered ht hJ hT hu he hk
    (by rw [hT.size,rank_facet hJ,Nat.add_sub_cancel]; exact le_max_right _ _)

theorem TwoLevel.extension_bound (ht : A.TwoLevel S) (hr : A.Reached S) (hf : A.Ex F S)
    {u : Func L} (hu : u ∈ A.V) (he : ∀ i ∈ F, |u i| ≤ 1) :
    ∃ v ∈ A.V, (∀ i ∈ F, v i = u i) ∧
      ∀ i ∈ S, |v i| ≤ max 1 (↑((A.rankV S - 1) / 2) : ℝ) := by
  let f := (1/2:ℝ) • (u+1)
  have hfv : f ∈ A.V := A.V.smul_mem _ (A.V.add_mem hu A.unit)
  have hfe : Effect F f := by
    intro i hi
    change 0 ≤ 1 / 2 * (u i + 1) ∧ 1 / 2 * (u i + 1) ≤ 1
    obtain ⟨ha,hb⟩ := abs_le.mp (he i hi)
    constructor <;> linarith
  obtain ⟨v,hv,he',hb⟩ := ht.centered_bound hr hf hfv hfe
  refine ⟨v,hv,fun i hi => ?_,hb⟩
  rw [he' i hi]
  simp [f]
  ring

#print axioms Hits.centered
#print axioms HasDeltas.centered
#print axioms TwoLevel.centered_bound
#print axioms TwoLevel.extension_bound
end Winter.Cloud
