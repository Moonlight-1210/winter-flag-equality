import WinterUnitalStar
import WinterStarRetract

/-! The norm-one endpoint and the exact cost on any facet. -/
noncomputable section
open scoped Classical
open Set AffineExtension
namespace Winter.Cloud.StarData
variable {L : Type*} {A : Cloud L} {S F G : Finset L} {x : L} {a : ℝ}
variable (D : StarData A S F)

theorem weight_one (hg : G ⊆ S) : ∑ y ∈ S \ F, D.weight G 1 y = (G.card : ℝ) := by
  have e (y) : D.block y ∩ G = G.filter (fun i => D.owner i = y) := by
    ext i
    rw [Finset.mem_inter,block,Finset.mem_filter,Finset.mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hg h.1,h.2⟩,h.1⟩⟩
  have h (y) : D.weight G 1 y = ((G.filter (fun i => D.owner i = y)).card : ℝ) := by
    simp [weight,quota,kept,e]
  have hm : Set.MapsTo D.owner (G : Set L) (↑(S \ F) : Set L) := fun _ hi => D.owner_top (hg hi)
  rw [Finset.sum_congr rfl (fun y _ => h y),← Nat.cast_sum,← Finset.card_eq_sum_card_fiberwise hm]

theorem unital_one (he : A.Ex G S) (hp : G ⊂ S) (hx : x ∈ S \ F) :
    A.UnitalLiftBound S G 1 ↔ G.card ≤ (D.block x).card := by
  rw [D.unital_iff he hp hx,D.weight_one he.1]
  simp

theorem unital_facet (hg : A.MaxFace G S) (hx : x ∈ S \ F) :
    A.UnitalLiftBound S G a ↔
      max 1 (2 * (D.block x).card * (((S \ F).card : ℝ)-1) / (S \ F).card - 1) ≤ a := by
  have hm : (0:ℝ) < (S \ F).card := by exact_mod_cast Finset.card_pos.mpr ⟨x,hx⟩
  have e (y) (hy : y ∈ S \ F) :
      D.weight G a y = max 0 ((D.block x).card - (a+1)/2) := by
    rw [weight,D.quota_eq hx G a hy,missing,(D.facet_structure hg).2 _ hy,Nat.cast_one,mul_one]
  rw [D.unital_iff hg.1 hg.2.1 hx,Finset.sum_congr rfl e,
    Finset.sum_const,nsmul_eq_mul,max_le_iff,sub_le_iff_le_add,div_le_iff₀ hm]
  apply and_congr_right
  intro _
  rw [mul_max_of_nonneg _ _ hm.le,mul_zero,max_le_iff,and_iff_right (Nat.cast_nonneg _)]
  constructor <;> intro h <;> linarith

theorem cross_facet (hg : A.MaxFace G S) (hx : x ∈ S \ F) (hs : (D.block x).card = 2)
    (hm : 2 ≤ (S \ F).card) :
    A.LinearLiftBound S G 1 ∧
    (A.UnitalLiftBound S G a ↔ 3 - 4 / ((S \ F).card : ℝ) ≤ a) := by
  have hm' : (2:ℝ) ≤ (S \ F).card := by exact_mod_cast hm
  have hp : (0:ℝ) < (S \ F).card := by linarith
  constructor
  · apply D.sufficient hg.1 hg.2.1
    refine ⟨le_rfl,?_⟩
    have e (y) (hy : y ∈ S \ F) : D.missing G y = 1 := by
      rw [missing,(D.facet_structure hg).2 _ hy,Nat.cast_one]
    have h (y) (hy : y ∈ S \ F) : D.kept G y = 1 := by
      have he := D.total G y
      rw [e _ hy,D.same_card hy hx,hs,Nat.cast_ofNat] at he
      linarith
    intro y hy z hz _
    rw [e _ hy,e _ hz,h _ hy,h _ hz,one_mul]
  rw [D.unital_facet hg hx,hs,Nat.cast_ofNat]
  have e : 2 * (2:ℝ) * (((S \ F).card : ℝ)-1) / (S \ F).card - 1 =
      3 - 4 / ((S \ F).card : ℝ) := by field_simp; ring
  have hl : 1 ≤ 3 - 4 / ((S \ F).card : ℝ) := by
    rw [le_sub_comm,div_le_iff₀ hp]
    linarith
  rw [e,max_eq_right hl]

theorem retract_unital {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P S F G : Finset E} (D : (polytope P).StarData S F)
    (he : (polytope P).Ex G S) (hp : G ⊂ S) :
    (polytope P).UnitalLiftBound S G 1 ↔
      ∃ r : E →ᵃ[ℝ] E, MapsTo r (convexHull ℝ (S : Set E)) (convexHull ℝ (G : Set E)) ∧
        ∀ z ∈ convexHull ℝ (G : Set E), r z = z := by
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr D.star.facet.2.1.2
  rw [D.unital_one he hp hx,D.retract_iff he hp hx]

#print axioms retract_unital
#print axioms unital_facet
#print axioms cross_facet
end Winter.Cloud.StarData
