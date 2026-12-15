import WinterRidgeLoss
import WinterSimultaneous

/-! The separate and simultaneous linear costs coincide on every
blocked simplex facet of a minimal nonsharp two-level face. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F : Finset L} {x y i : L} {r : L → Func L}

def zeroSet (F : Finset L) (r : L → Func L) (x : L) := F.filter fun i => r i x = 0

theorem BinaryBarycentric.equal_zeros (b : A.BinaryBarycentric S F r)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hx : x ∈ S \ F) (hy : y ∈ S \ F) :
    (zeroSet F r x).card = (zeroSet F r y).card := by
  have he (j) (hj : j ∈ F) : (∑ i ∈ F, r i) j = (1 : Func L) j := by
    rw [Finset.sum_apply]
    exact (Finset.sum_eq_single_of_mem j hj
      (fun i hi hn => by simp [(b i hi).2.2 j hj,hn])).trans (by simp [(b j hj).2.2 j hj])
  have e (z) (hz : z ∈ S) : (∑ i ∈ F, r i) z + ((zeroSet F r z).card : ℝ) = F.card := by
    have ec : ((zeroSet F r z).card : ℝ) = ∑ i ∈ F, if r i z = 0 then (1:ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp [zeroSet]
    rw [ec,Finset.sum_apply,← Finset.sum_add_distrib]
    have hc : ∀ i ∈ F, r i z + (if r i z = 0 then (1:ℝ) else 0) = 1 := by
      intro i hi
      rcases (b i hi).2.1 _ hz with h|h <;> norm_num [h]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  have hd := ht.equal_diff hf hx hxf hy hyf (A.V.sum_mem fun i hi => (b i hi).1) A.unit he
  simp only [Pi.one_apply] at hd
  have h : ((zeroSet F r x).card : ℝ) = (zeroSet F r y).card := by
    linarith [e x hx,e y hy]
  exact_mod_cast h

theorem FirstLoss.disjoint_zeros (h : A.FirstLoss S F) (ht : A.TwoLevel A.P)
    (b : A.BinaryBarycentric S F r) (hx : x ∈ S \ F) (hy : y ∈ S \ F)
    {u : Func L} (hu : u ∈ A.V) (hb : ∀ z ∈ F, u z = 0 ∨ u z = 1)
    (hd : 1 < u x - u y) : Disjoint (zeroSet F r x) (zeroSet F r y) := by
  rw [Finset.disjoint_left]
  intro i hxi hyi
  obtain ⟨hi,hx0⟩ := Finset.mem_filter.mp hxi
  obtain ⟨_,hy0⟩ := Finset.mem_filter.mp hyi
  obtain ⟨hr,hbin,he⟩ := b i hi
  have hf := h.pair.1
  have hn : (F.erase i).Nonempty := by
    by_contra hn
    have hc (j) (hj : j ∈ F) : u j = (u i • (1 : Func L)) j := by
      have e : j = i := by_contra fun ne => hn ⟨j,Finset.mem_erase.mpr ⟨ne,hj⟩⟩
      simp [e]
    obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
    have e := (ht.face h.face).equal_diff hf hx hxf hy hyf hu (A.V.smul_mem _ A.unit) hc
    simp at e
    linarith
  have h0 (j) (hj : j ∈ F.erase i) : r i j = 0 := by
    obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
    rw [he j hj,if_neg ne.symm]
  have hm : A.MaxFace (F.erase i) F := by
    refine ⟨⟨Finset.erase_subset _ _,hn,r i,hr,h0,?_⟩,Finset.erase_ssubset hi,?_⟩
    · intro j hj hn'
      have e : i = j := by_contra fun ne => hn' (Finset.mem_erase.mpr ⟨Ne.symm ne,hj⟩)
      rw [he j hj,if_pos e]
      exact zero_lt_one
    intro G hg hl hs j hj
    refine Finset.mem_erase.mpr ⟨?_,hg.1 hj⟩
    intro e
    apply hs.2
    intro k hk
    by_cases he' : k = i
    · rwa [he',← e]
    exact hl (Finset.mem_erase.mpr ⟨he',hk⟩)
  exact h.ridge_slack ht hx hy hu hb hd hm hr
    (fun z hz => (hbin z hz).elim (fun e => e.ge) (fun e => zero_le_one.trans_eq e.symm))
    h0 hi (by simp [he i hi]) hx0 hy0

theorem BinaryBarycentric.zero_bound (b : A.BinaryBarycentric S F r)
    (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hx : x ∈ S \ F) (a : ℝ) (ha : 1 ≤ a) (hk : ((zeroSet F r x).card : ℝ) ≤ a) :
    A.LinearLiftBound S F a := by
  refine (linearLiftBound_iff_radius ht hf b _).mpr ⟨ha,fun _ => 1,?_⟩
  intro z hz
  rw [Finset.sum_coe_sort F (fun i => |r i z-1|)]
  rw [b.equal_zeros ht hf hx hz] at hk
  have e : ∑ i ∈ F, |r i z-1| = ∑ i ∈ F, if r i z = 0 then (1:ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    rcases (b i hi).2.1 _ (Finset.mem_sdiff.mp hz).1 with h|h <;> norm_num [h]
  rw [e,← Finset.sum_filter]
  simpa [zeroSet] using hk

#print axioms BinaryBarycentric.equal_zeros
#print axioms FirstLoss.disjoint_zeros
#print axioms BinaryBarycentric.zero_bound
end Winter.Cloud

namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F : Finset L} {x y z : L} {r : L → Func L}

theorem FirstLoss.simplex_witness (h : A.FirstLoss S F) (ht : A.TwoLevel A.P)
    (b : A.BinaryBarycentric S F r) :
    ∃ x ∈ S \ F, ∃ y ∈ S \ F, Disjoint (zeroSet F r x) (zeroSet F r y) ∧
      ∀ a : ℝ, A.LiftBound S F a → 2 ≤ a := by
  obtain ⟨hf,x,hx,y,hy,p,q,hp,hq,he⟩ := h.pair
  have hs : F ⊆ A.P := hf.1.1.trans h.face.1
  have hu := A.V.add_mem hp.1.1 hq.1.1
  have hb (i) (hi : i ∈ F) : (p+q) i = 0 ∨ (p+q) i = 1 := by
    simp only [Pi.add_apply]
    rcases hp.1.binary i (hs hi) with h|h <;> rcases hq.1.binary i (hs hi) with e|e <;>
      (first | left; linarith [he i hi] | right; linarith [he i hi])
  have hd : (p+q) x - (p+q) y = 2 := by norm_num [hp.2,hq.2]
  refine ⟨x,hx,y,hy,h.disjoint_zeros ht b hx hy hu hb (by linarith),?_⟩
  intro a ha
  have hv := A.V.sub_mem (A.V.add_mem hu hu) A.unit
  obtain ⟨v,hv',ev,hv1⟩ := ha _ hv (by
    intro i hi
    simp only [Pi.sub_apply,Pi.add_apply,Pi.one_apply]
    rcases hb i hi with e|e <;> simp only [Pi.add_apply] at e <;> rw [e] <;> norm_num)
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  have e := (ht.face h.face).equal_diff hf hx hxf hy hyf hv' hv ev
  simp only [Pi.sub_apply,Pi.add_apply,Pi.one_apply] at e hd
  linarith [(abs_le.mp (hv1 x hx)).2,(abs_le.mp (hv1 y hy)).1]

theorem FirstLoss.simplex_cost (h : A.FirstLoss S F) (ht : A.TwoLevel A.P)
    (b : A.BinaryBarycentric S F r) (hz : z ∈ S \ F) :
    2 ≤ (zeroSet F r z).card ∧ ∀ a : ℝ,
      (A.LiftBound S F a ↔ ((zeroSet F r z).card : ℝ) ≤ a) ∧
      (A.LinearLiftBound S F a ↔ ((zeroSet F r z).card : ℝ) ≤ a) := by
  have hf := h.pair.1
  have ht' := ht.face h.face
  obtain ⟨x,hx,y,hy,hd,hl⟩ := h.simplex_witness ht b
  have e : columnDist F r x y = (zeroSet F r z).card + (zeroSet F r z).card := by
    have he : F.filter (fun i => r i x ≠ r i y) = zeroSet F r x ∪ zeroSet F r y := by
      ext i
      by_cases hi : i ∈ F
      · have hn : ¬ (r i x = 0 ∧ r i y = 0) := fun ⟨h1,h2⟩ =>
          Finset.disjoint_left.mp hd (Finset.mem_filter.mpr ⟨hi,h1⟩)
            (Finset.mem_filter.mpr ⟨hi,h2⟩)
        rcases (b i hi).2.1 x (Finset.mem_sdiff.mp hx).1 with a|a <;>
          rcases (b i hi).2.1 y (Finset.mem_sdiff.mp hy).1 with c|c <;>
            simp [zeroSet,hi,a,c] at hn ⊢
      simp [zeroSet,hi]
    rw [columnDist,he,Finset.card_union_of_disjoint hd,b.equal_zeros ht' hf hx hz,
      b.equal_zeros ht' hf hy hz]
  have hk : (2:ℝ) ≤ (zeroSet F r z).card := by
    have hu := b.zero_bound ht' hf hz (max 1 (↑(zeroSet F r z).card : ℝ))
      (le_max_left _ _) (le_max_right _ _)
    exact (le_max_iff.mp (hl _ hu.scalar)).resolve_left (by norm_num)
  refine ⟨by exact_mod_cast hk,fun a => ?_⟩
  have lower (ha : A.LiftBound S F a) : ((zeroSet F r z).card : ℝ) ≤ a := by
    have he := ((liftBound_iff_columns ht' hf b _).mp ha).2 x hx y hy
    rw [e,Nat.cast_add] at he
    linarith
  have upper (ha : ((zeroSet F r z).card : ℝ) ≤ a) : A.LinearLiftBound S F a :=
    b.zero_bound ht' hf hz a (by linarith) ha
  exact ⟨⟨lower,fun ha => (upper ha).scalar⟩,⟨fun ha => lower ha.scalar,upper⟩⟩

#print axioms FirstLoss.simplex_witness
#print axioms FirstLoss.simplex_cost
end Winter.Cloud
