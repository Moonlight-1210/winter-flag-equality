import WinterColorEstimate
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! Rounding the stable-set relaxation in a perfect graph. The
definition of perfection below uses the clique bound for every
induced subgraph. All weights are nonnegative and real. -/
noncomputable section
open scoped Classical
open Finset
namespace Winter.Coloring
variable {V : Type*} {G : SimpleGraph V} {s : Finset V} {k : ℕ}

def Stable (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ G.Adj i j

def Clique (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → G.Adj i j

def Covered (G : SimpleGraph V) (k : ℕ) (s : Finset V) : Prop :=
  ∃ C : Finset (Finset V), C.card ≤ k ∧ (∀ A ∈ C, Stable G A) ∧
    ∀ i ∈ s, ∃ A ∈ C, i ∈ A

def Perfect (G : SimpleGraph V) : Prop :=
  ∀ (s : Finset V) (m : ℕ), (∀ D ⊆ s, Clique G D → D.card ≤ m) → Covered G m s

theorem Covered.add (hs : Covered G k s) {A : Finset V} (ha : Stable G A) :
    Covered G (k+1) (s ∪ A) := by
  obtain ⟨C,hc,hst,hh⟩ := hs
  refine ⟨insert A C,(card_insert_le _ _).trans (Nat.succ_le_succ hc),?_,?_⟩
  · intro B hb
    rcases mem_insert.mp hb with rfl|hb
    · exact ha
    exact hst _ hb
  intro i hi
  rcases mem_union.mp hi with h|h
  · obtain ⟨B,hb,hi⟩ := hh i h
    exact ⟨B,mem_insert_of_mem hb,hi⟩
  exact ⟨A,mem_insert_self _ _,h⟩

private theorem select {L : Type*} (a : L → ℝ) (C : Finset L) (k : ℕ) (hk : k ≤ C.card) :
    ∃ D ⊆ C, D.card = k ∧ (k:ℝ)*(∑ i ∈ C, a i) ≤ C.card*(∑ i ∈ D, a i) := by
  induction k generalizing C with
  | zero => exact ⟨∅,empty_subset _,by simp⟩
  | succ k ih =>
    obtain ⟨i,hi,hmax⟩ := C.exists_max_image a (card_pos.mp (by omega))
    have hcard := card_erase_of_mem hi
    obtain ⟨D,hd,he,hl⟩ := ih (C.erase i) (by omega)
    have ni : i ∉ D := fun h => notMem_erase _ _ (hd h)
    refine ⟨insert i D,insert_subset hi (hd.trans (erase_subset _ _)),by
      rw [card_insert_of_notMem ni,he],?_⟩
    have sub := hd.trans (erase_subset i C)
    have hav := (sum_le_sum fun j hj => hmax j (mem_sdiff.mp hj).1 :
       (∑ j ∈ C \ D, a j) ≤ ∑ _j ∈ C \ D, a i)
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,he,Nat.cast_sub (by omega)] at hav
    have hav' := sum_sdiff sub (f := a)
    have hs := sum_erase_add _ a hi
    rw [sum_insert ni,Nat.cast_succ]
    rw [hcard,Nat.cast_sub (by omega),Nat.cast_one] at hl
    linarith only [hl,hav,hav',congrArg (fun b : ℝ => k*b) hs]

variable {w : V → ℝ}

theorem Covered.keep {m : ℕ} (hs : Covered G m s) (hk : k ≤ m) (hw : ∀ i, 0 ≤ w i) :
    ∃ t : Finset V, Covered G k t ∧ (k:ℝ)*(∑ i ∈ s, w i) ≤ m*(∑ i ∈ t, w i) := by
  obtain ⟨C,hc,hst,hh⟩ := hs
  by_cases h : C.card ≤ k
  · exact ⟨s,⟨C,h,hst,hh⟩,mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
      (sum_nonneg fun i _ => hw i)⟩
  choose! f hf he using hh
  let a (A) := ∑ i ∈ s, if f i = A then w i else 0
  obtain ⟨D,hd,hsize,hl⟩ := select a C k (le_of_not_ge h)
  let t := s.filter fun i => f i ∈ D
  have sum (B : Finset (Finset V)) : (∑ A ∈ B, a A) = ∑ i ∈ s.filter (fun i => f i ∈ B), w i := by
    unfold a
    rw [sum_comm,sum_filter]
    exact sum_congr rfl fun i _ => by simp [eq_comm]
  rw [sum C,sum D,filter_true_of_mem (fun i hi => hf i hi)] at hl
  refine ⟨t,⟨D,hsize.le,fun A ha => hst A (hd ha),?_⟩,hl.trans ?_⟩
  · intro i hi
    obtain ⟨hi,hD⟩ := mem_filter.mp hi
    exact ⟨_,hD,he i hi⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sum_nonneg fun i _ => hw i)

variable [Fintype V] {x : V → ℝ}

/-- A stable set has at least the weighted value of x/k for every
nonnegative objective. This is the support-function form of the LP. -/
def Feasible (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
  ∀ a : V → ℝ, (∀ i, 0 ≤ a i) → ∃ A : Finset V, Stable G A ∧
    (∑ i, a i * x i) ≤ k * ∑ i ∈ A, a i

theorem Feasible.clique (hx : Feasible G k x) (hs : Clique G s) :
    ∑ i ∈ s, x i ≤ (k:ℝ) := by
  obtain ⟨A,ha,hh⟩ := hx.2 (fun i => if i ∈ s then 1 else 0) (fun i => by split <;> simp)
  have h : (A.filter fun i => i ∈ s).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,hsi⟩ := mem_filter.mp hi
    obtain ⟨hj,hsj⟩ := mem_filter.mp hj
    by_contra he
    exact ha i hi j hj he (hs i hsi j hsj he)
  have e : (∑ i ∈ A, if i ∈ s then (1:ℝ) else 0) ≤ 1 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast h
  have hl := hh.trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))
  simpa [ite_mul,← sum_filter] using hl

theorem Feasible.threshold (hx : Feasible G k x) (hg : Perfect G) (hk : 0 < k)
    (hw : ∀ i, 0 ≤ w i) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    ∃ t : Finset V, Covered G k t ∧ ∑ i, w i * bonus z (x i) ≤ ∑ i ∈ t, w i := by
  let B := univ.filter fun i => z ≤ x i
  let m := ⌊(k:ℝ)/z⌋₊
  have hm : k ≤ m := Nat.le_floor (le_div_iff₀ hz |>.mpr
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hz'))
  have hc : Covered G m B := by
    apply hg
    intro D hd hcl
    apply Nat.le_floor
    rw [le_div_iff₀ hz]
    refine le_trans ?_ (hx.clique hcl)
    simpa using (sum_le_sum (fun i hi => (mem_filter.mp (hd hi)).2) :
      (∑ _i ∈ D, z) ≤ ∑ i ∈ D, x i)
  obtain ⟨t,ht,hval⟩ := hc.keep hm hw
  refine ⟨t,ht,?_⟩
  have e : (∑ i, w i * bonus z (x i)) = z * ∑ i ∈ B, w i := by
    unfold B bonus
    rw [sum_filter,mul_sum]
    simp [mul_ite,mul_comm]
  rw [e]
  have hf : (m:ℝ) ≤ k/z := Nat.floor_le (by positivity)
  have hval' := hval.trans (mul_le_mul_of_nonneg_right hf (sum_nonneg (fun i _ => hw i)))
  rw [div_mul_eq_mul_div,le_div_iff₀ hz] at hval'
  exact le_of_mul_le_mul_left (by linarith only [hval'] : (k:ℝ) * _ ≤ (k:ℝ) * _)
    (by positivity : (0:ℝ) < k)

#print axioms Covered.keep
#print axioms Feasible.clique
#print axioms Feasible.threshold
end Winter.Coloring
