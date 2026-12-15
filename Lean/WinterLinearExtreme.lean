import WinterSimultaneous
import WinterCartesian

/-! In even dimension the maximum simultaneous extension cost on a
simplex facet is reached exactly at a complementary pair of columns. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F : Finset L} {r : L → Func L}
  {k : ℕ} {x z : L}

private theorem interpolate_diff (h : A.BinaryBarycentric S F r)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hx : x ∈ S \ F) (hz : z ∈ S \ F) {u : Func L} (hu : u ∈ A.V) :
    (∑ i ∈ F, u i * r i x) - (∑ i ∈ F, u i * r i z) = u x - u z := by
  let v := ∑ i ∈ F, u i • r i
  have hv : v ∈ A.V := A.V.sum_mem (fun i hi => A.V.smul_mem _ (h i hi).1)
  have e (j) (hj : j ∈ F) : v j = u j := by
    unfold v
    rw [Finset.sum_apply]
    exact (Finset.sum_eq_single_of_mem j hj
      (fun i hi hn => by simp [(h i hi).2.2 j hj,hn])).trans
        (by simp [(h j hj).2.2 j hj])
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hz,hzf⟩ := Finset.mem_sdiff.mp hz
  simpa [v,Finset.sum_apply] using ht.equal_diff hf hx hxf hz hzf hv hu e

private def opposite (F : Finset L) (r : L → Func L) (x : L) : Func L →ₗ[ℝ] ℝ :=
  atLabel x + ∑ i ∈ F, (1 - 2*r i x) • atLabel i

private theorem opp_val (u : Func L) :
    opposite F r x u = u x + ∑ i ∈ F, (1 - 2*r i x) * u i := by
  simp only [opposite,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl

private theorem opp_int (h : A.BinaryBarycentric S F r) (hs : F ⊆ S)
    (hx : x ∈ S) {u : Func L} (hu : A.Coord S u) :
    ∃ n : ℤ, opposite F r x u = n := by
  let b (v : ℝ) : ℤ := if v = 1 then 1 else 0
  have hb {v : ℝ} (e : v = 0 ∨ v = 1) : (b v : ℝ) = v := by
    rcases e with e|e <;> simp [b,e]
  refine ⟨b (u x) + ∑ i ∈ F, (1-2*b (r i x)) * b (u i),?_⟩
  rw [opp_val,Int.cast_add,hb (hu.2 x hx),Int.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  rw [hb ((h i hi).2.1 _ hx),hb (hu.2 i (hs hi))]

private theorem opp_bad (h : A.BinaryBarycentric S F r)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S) (hx : x ∈ S \ F)
    (h1 : opposite F r x 1 = 1)
    (hn : ∀ y ∈ S \ F, ∃ i ∈ F, r i x = r i y) :
    ∃ u, A.Coord S u ∧ opposite F r x u ≤ -1 := by
  have hx' := (Finset.mem_sdiff.mp hx).1
  by_contra! he
  have hb (u) (hu : A.Coord S u) : opposite F r x u = 0 ∨ opposite F r x u = 1 := by
    have hlo := he u hu
    have hup := he _ hu.flip
    rw [map_sub,h1] at hup
    obtain ⟨n,hn⟩ := opp_int h hf.1.1 hx' hu
    rw [hn] at hlo hup ⊢
    have hl : (-1:ℤ) < n := by exact_mod_cast hlo
    have hr : n < (2:ℤ) := by exact_mod_cast (show (n:ℝ) < 2 by linarith)
    exact_mod_cast (show n = 0 ∨ n = 1 by omega)
  have hz (u) (_ : u ∈ A.V) (he' : ∀ i ∈ S, u i = 0) : opposite F r x u = 0 := by
    rw [opp_val,he' x hx',zero_add]
    exact Finset.sum_eq_zero (fun i hi => by rw [he' i (hf.1.1 hi),mul_zero])
  obtain ⟨y,hy,ey⟩ := ht.realize ⟨x,hx'⟩ _ hz h1 hb
  have hyf : y ∉ F := by
    intro hyf
    obtain ⟨g,hg,h0,hg1⟩ := ht hf
    have e := ey g hg
    rw [opp_val,hg1 x hx' (Finset.mem_sdiff.mp hx).2,
      Finset.sum_eq_zero (fun i hi => by rw [h0 i hi,mul_zero]),h0 y hyf] at e
    norm_num at e
  obtain ⟨i,hi,ei⟩ := hn y (Finset.mem_sdiff.mpr ⟨hy,hyf⟩)
  have e := ey _ (h i hi).1
  rw [opp_val,Finset.sum_eq_single_of_mem i hi
    (fun j hj hne => by simp [(h i hi).2.2 j hj,hne.symm]),(h i hi).2.2 i hi,if_pos rfl] at e
  rcases (h i hi).2.1 x hx' with p|p <;> linarith

private theorem balanced_center (h : A.BinaryBarycentric S F r)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S) (hc : F.card = 2*k)
    (hw : ∀ z ∈ S \ F, ∑ i ∈ F, r i z = (k:ℝ))
    (hn : ∀ x ∈ S \ F, ∀ y ∈ S \ F, ∃ i ∈ F, r i x = r i y)
    (x) (hx : x ∈ S \ F) :
    ∃ c : F → ℝ, (∀ z ∈ S \ F, (∑ i : F, |r i z - c i|) ≤ k) ∧
      (∑ i : F, |r i x - c i|) < k := by
  have h1 : opposite F r x 1 = 1 := by
    rw [opp_val]
    simp only [Pi.one_apply,mul_one,Finset.sum_sub_distrib,← Finset.mul_sum,
      hw x hx,Finset.sum_const,nsmul_eq_mul,hc]
    push_cast
    ring
  obtain ⟨u,hu,he⟩ := opp_bad h ht hf hx h1 (hn x hx)
  have e (z) (hz : z ∈ S \ F) :
      ∑ i : F, |r i z - u i| = (k:ℝ) + opposite F r x u + u x - 2*u z := by
    have hd := interpolate_diff h ht hf hx hz hu.1
    rw [Finset.sum_coe_sort F (fun i => |r i z - u i|),opp_val]
    have er : ∑ i ∈ F, |r i z - u i| = ∑ i ∈ F, (r i z + u i - 2*(u i*r i z)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rcases (h i hi).2.1 z (Finset.mem_sdiff.mp hz).1 with a|a <;>
        rcases hu.2 i (hf.1.1 hi) with b|b <;> norm_num [a,b]
    have ex : ∑ i ∈ F, (1 - 2*r i x)*u i = ∑ i ∈ F, (u i - 2*(u i*r i x)) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [er,ex,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_sub_distrib,← Finset.mul_sum,hw z hz]
    linarith
  have hx' := hu.effect x (Finset.mem_sdiff.mp hx).1
  refine ⟨fun i => u i,fun z hz => ?_,?_⟩
  · rw [e z hz]
    linarith [(hu.effect z (Finset.mem_sdiff.mp hz).1).1]
  rw [e x hx]
  linarith

private theorem strict_center (h : A.BinaryBarycentric S F r)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S) (hc : F.card = 2*k)
    (hn : ∀ x ∈ S \ F, ∀ y ∈ S \ F, ∃ i ∈ F, r i x = r i y) :
    ∃ c : F → ℝ, ∀ z ∈ S \ F, (∑ i : F, |r i z - c i|) < k := by
  let H := S \ F
  have hH : H.Nonempty := Finset.sdiff_nonempty.mpr hf.2.1.2
  obtain ⟨p,hp⟩ := hH
  let w (x : L) := ∑ i ∈ F, r i x
  have hw (z) (hz : z ∈ H) : w z = w p := by
    have e := interpolate_diff h ht hf hz hp A.unit
    simpa [w,sub_eq_zero] using e
  rcases lt_trichotomy (w p) (k:ℝ) with hlo|he|hhi
  · refine ⟨0,fun z hz => ?_⟩
    have e : ∑ i : F, |r i z - (0 : F → ℝ) i| = w z := by
      simp only [Pi.zero_apply]
      rw [Finset.sum_coe_sort F (fun i => |r i z - 0|)]
      apply Finset.sum_congr rfl
      intro i hi
      rcases (h i hi).2.1 z (Finset.mem_sdiff.mp hz).1 with e|e <;> simp [e]
    exact e.trans_lt ((hw z hz).trans_lt hlo)
  · choose! c hc' hlt using balanced_center h ht hf hc (fun z hz => (hw z hz).trans he) hn
    have hp' : 0 < (H.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (show H.Nonempty from ⟨p,hp⟩)
    let b : F → ℝ := fun i => (∑ x ∈ H, c x i) / H.card
    refine ⟨b,fun z hz => ?_⟩
    have bound (i : F) : |r i z - b i| ≤ (∑ x ∈ H, |r i z - c x i|) / H.card := by
      have e : r i z - b i = (∑ x ∈ H, (r i z - c x i)) / H.card := by
        rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
        unfold b
        field_simp
      rw [e,abs_div,abs_of_pos hp']
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hp'.le
    refine lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => bound i)) ?_
    rw [← Finset.sum_div,Finset.sum_comm,div_lt_iff₀ hp']
    have e : ∑ _x ∈ H, (k:ℝ) = k * (H.card : ℝ) := by simp [mul_comm]
    rw [← e]
    exact Finset.sum_lt_sum (fun x hx => hc' x hx z hz) ⟨z,hz,hlt z hz⟩
  · refine ⟨1,fun z hz => ?_⟩
    have e : ∑ i : F, |r i z - (1 : F → ℝ) i| = ∑ i ∈ F, (1-r i z) := by
      simp only [Pi.one_apply]
      rw [Finset.sum_coe_sort F (fun i => |r i z - 1|)]
      apply Finset.sum_congr rfl
      intro i hi
      rcases (h i hi).2.1 z (Finset.mem_sdiff.mp hz).1 with e|e <;> norm_num [e]
    rw [e,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,hc]
    change (↑(2*k) : ℝ) - w z < _
    rw [hw z hz]
    push_cast
    linarith

/-- An extension operator of norm at most half the even facet size exists. -/
theorem BinaryBarycentric.linear_bound (h : A.BinaryBarycentric S F r)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S) (hc : F.card = 2*k) (hk : 2 ≤ k) :
    A.LinearLiftBound S F k := by
  refine (linearLiftBound_iff_radius ht hf h k).mpr
    ⟨by exact_mod_cast (show 1 ≤ k by omega),fun _ => 1/2,?_⟩
  intro z hz
  have e (i : F) : |r i z - 1/2| = 1/2 := by
    rcases (h i i.property).2.1 z (Finset.mem_sdiff.mp hz).1 with p|p <;> norm_num [p]
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,hc]
  push_cast
  linarith

/-- The upper bound is attained exactly when two columns are complementary.
Thus simultaneous and individual extension have the same extremizers. -/
theorem linear_extremal_iff_columns (h : A.BinaryBarycentric S F r)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S) (hc : F.card = 2*k) (hk : 2 ≤ k) :
    (¬ ∃ a : ℝ, a < k ∧ A.LinearLiftBound S F a) ↔
      ∃ x ∈ S \ F, ∃ y ∈ S \ F, ∀ i ∈ F, r i x ≠ r i y := by
  constructor
  · intro hno
    by_contra! hn
    obtain ⟨c,he⟩ := strict_center h ht hf hc hn
    obtain ⟨z,hz,hmax⟩ := (S \ F).exists_max_image (fun y => ∑ i : F, |r i y - c i|)
      (Finset.sdiff_nonempty.mpr hf.2.1.2)
    have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    apply hno
    refine ⟨max 1 (∑ i : F, |r i z - c i|), max_lt hk' (he z hz),?_⟩
    exact (linearLiftBound_iff_radius ht hf h _).mpr
      ⟨le_max_left _ _,c,fun y hy => (hmax y hy).trans (le_max_right _ _)⟩
  rintro ⟨x,hx,y,hy,hd⟩ ⟨a,ha,hL⟩
  have he := ((liftBound_iff_columns ht hf h _).mp hL.scalar).2 x hx y hy
  unfold columnDist at he
  rw [Finset.filter_true_of_mem hd,hc] at he
  push_cast at he
  linarith

#print axioms BinaryBarycentric.linear_bound
#print axioms linear_extremal_iff_columns
end Winter.Cloud
