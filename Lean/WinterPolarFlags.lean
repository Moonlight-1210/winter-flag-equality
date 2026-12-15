import WinterFlags
import WinterMakai
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
Polar duality for the maximal chains of nonempty exposed faces.
The support correspondence reverses inclusion on proper faces. Matching
each whole body with the other preserves comparability on all faces.
The flag bijection itself does not require a polyhedrality hypothesis.
-/
noncomputable section
open Set
open scoped Classical RealInnerProductSpace Topology
namespace Winter
namespace PolarFlags
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P Q F G : Set E}

def dual (Q F : Set E) := {y ∈ Q | ∀ x ∈ F, ⟪x,y⟫ = 1}

theorem antitone (Q : Set E) : Antitone (dual Q) :=
  fun _ _ h _ hy => ⟨hy.1, fun x hx => hy.2 x (h hx)⟩

private theorem finite_exposed (hpq : Makai.polar P = Q)
    (hF : F.Finite) (hsub : F ⊆ P) : IsExposed ℝ Q (dual Q F) := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    have he : dual Q ∅ = Q := by simp [dual]
    rw [he]

  | @insert x F hx _ ih =>
    have hxP := hsub (mem_insert x F)
    have hb (y) (hy : y ∈ Q) : ⟪x,y⟫ ≤ 1 := by
      rw [← hpq] at hy
      exact hy x hxP
    have he : dual Q (insert x F) = {y ∈ Q | ⟪x,y⟫ = 1} ∩ dual Q F := by
      ext y
      simp [dual]

    rw [he]
    refine IsExposed.inter ?_ (ih ((subset_insert x F).trans hsub))
    rintro ⟨z,hz,hz'⟩
    refine ⟨innerSL ℝ x,?_⟩
    ext y
    change (y ∈ Q ∧ ⟪x,y⟫ = 1) ↔ (y ∈ Q ∧ ∀ w ∈ Q, ⟪x,w⟫ ≤ ⟪x,y⟫)
    exact ⟨fun h => ⟨h.1,fun w hw => (hb w hw).trans_eq h.2.symm⟩,
      fun h => ⟨h.1,le_antisymm (hb y h.1) (hz'.symm.trans_le (h.2 z hz))⟩⟩

variable [FiniteDimensional ℝ E]

theorem exposed (hpq : Makai.polar P = Q) (hsub : F ⊆ P) :
    IsExposed ℝ Q (dual Q F) := by
  intro hn
  obtain ⟨z,hz⟩ := hn
  obtain ⟨T,ht,hs,hi⟩ := exists_linearIndependent ℝ F
  have ht' : T.Finite := Set.finite_coe_iff.mp hi.finite
  have he : dual Q F = dual Q T := by
    apply Subset.antisymm (antitone Q ht)
    intro y hy
    refine ⟨hy.1,fun x hx => ?_⟩
    have hm : x ∈ Submodule.span ℝ T := hs.symm ▸ Submodule.subset_span hx
    suffices ⟪x,y⟫ = ⟪x,z⟫ from this.trans (hz.2 x hx)
    clear hx
    induction hm using Submodule.span_induction with
    | mem x hx => exact (hy.2 x hx).trans (hz.2 x (ht hx)).symm
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left,inner_add_left,ha,hb]
    | smul t a _ ha => rw [real_inner_smul_left,real_inner_smul_left,ha]
  rw [he]
  exact finite_exposed hpq ht' (ht.trans hsub) (he ▸ ⟨z,hz⟩)

theorem witness (hP : (0:E) ∈ interior P) (hpq : Makai.polar P = Q)
    (F : ExposedFace P) (hf : F.val ≠ P) :
    ∃ y ∈ Q, ∀ x ∈ P, x ∈ F.val ↔ ⟪x,y⟫ = 1 := by
  obtain ⟨l,hl⟩ := F.property.2 F.property.1
  obtain ⟨a,ha⟩ := F.property.1
  have ha' := ha
  rw [hl] at ha'
  have hpos : 0 < l a := by
    obtain ⟨z,hz,hzf⟩ := Set.not_subset.mp (show ¬P ⊆ F.val from
      fun h => hf (Subset.antisymm F.property.2.subset h))
    have hlt : l z < l a := lt_of_not_ge fun h => hzf (by
      rw [hl]
      exact ⟨hz,fun w hw => (ha'.2 w hw).trans h⟩)
    have hc : ContinuousAt (fun t : ℝ => t • (-z)) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    obtain ⟨δ,hd,hb⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds
      (show P ∈ 𝓝 ((0:ℝ) • (-z)) by simpa using mem_interior_iff_mem_nhds.mp hP))
    have hh : δ / 2 ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    have hmax := ha'.2 _ (hb hh)
    rw [map_smul,map_neg,smul_eq_mul] at hmax
    by_contra! hna
    exact (not_lt_of_ge (hmax.trans hna)) (mul_pos (by positivity) (neg_pos.mpr (hlt.trans_le hna)))
  obtain ⟨v,hv⟩ := (InnerProductSpace.toDual ℝ E).surjective l
  have hv' (x : E) : ⟪x,(l a)⁻¹ • v⟫ = (l a)⁻¹ * l x := by
    rw [real_inner_smul_right,real_inner_comm v x]
    exact congrArg ((l a)⁻¹ * ·) (congrArg (fun p : StrongDual ℝ E => p x) hv)
  refine ⟨(l a)⁻¹ • v,?_,?_⟩
  · rw [← hpq]
    intro x hx
    rw [hv',inv_mul_le_iff₀ hpos,mul_one]
    exact ha'.2 x hx
  intro x hx
  rw [hv',hl,← div_eq_inv_mul,div_eq_iff hpos.ne',one_mul]
  exact ⟨fun h => le_antisymm (ha'.2 x hx) (h.2 a ha'.1),
    fun h => ⟨hx,fun w hw => (ha'.2 w hw).trans_eq h.symm⟩⟩

theorem dual_dual (hP : (0:E) ∈ interior P) (hpq : Makai.polar P = Q)
    (F : ExposedFace P) (hf : F.val ≠ P) : dual P (dual Q F.val) = F.val := by
  obtain ⟨y,hy,hs⟩ := witness hP hpq F hf
  ext x
  constructor
  · intro hx
    have hy' : y ∈ dual Q F.val :=
      ⟨hy,fun z hz => (hs z (F.property.2.subset hz)).mp hz⟩
    exact (hs x hx.1).mpr ((real_inner_comm y x).trans (hx.2 y hy'))
  · exact fun hx => ⟨F.property.2.subset hx,
      fun z hz => (real_inner_comm x z).trans (hz.2 x hx)⟩

def turn (hP : (0:E) ∈ interior P) (hQ : (0:E) ∈ interior Q)
    (hpq : Makai.polar P = Q) (F : ExposedFace P) : ExposedFace Q :=
  if hf : F.val = P then
    ⟨Q, ⟨0,interior_subset hQ⟩, IsExposed.refl _⟩
  else
    ⟨dual Q F.val,by
      obtain ⟨y,hy,hs⟩ := witness hP hpq F hf
      exact ⟨y,hy, fun x hx => (hs x (F.property.2.subset hx)).mp hx⟩,
      exposed hpq F.property.2.subset⟩

variable (hP : (0:E) ∈ interior P) (hQ : (0:E) ∈ interior Q)
    (hpq : Makai.polar P = Q) (hqp : Makai.polar Q = P)

theorem turn_full (F : ExposedFace P) (hf : F.val = P) :
    (turn hP hQ hpq F).val = Q := by simp [turn,hf]

theorem turn_proper (F : ExposedFace P) (hf : F.val ≠ P) :
    (turn hP hQ hpq F).val = dual Q F.val := by simp [turn,hf]

theorem invol (F : ExposedFace P) :
    turn hQ hP hqp (turn hP hQ hpq F) = F := by
  apply Subtype.ext
  by_cases hf : F.val = P
  · simp [turn, hf]
  have he : (turn hP hQ hpq F).val = dual Q F.val := by simp [turn,hf]
  have hn : (turn hP hQ hpq F).val ≠ Q := by
    rw [he]
    intro ht
    have h0 : (0:E) ∈ dual Q F.val := ht.symm ▸ interior_subset hQ
    obtain ⟨x,hx⟩ := F.property.1
    simpa using h0.2 x hx
  rw [turn_proper hQ hP hqp _ hn,he,dual_dual hP hpq F hf]

theorem comparable (F G : ExposedFace P) (h : F ≤ G ∨ G ≤ F) :
    turn hP hQ hpq F ≤ turn hP hQ hpq G ∨ turn hP hQ hpq G ≤ turn hP hQ hpq F := by
  by_cases hf : F.val = P
  · right
    change (turn hP hQ hpq G).val ⊆ (turn hP hQ hpq F).val
    rw [turn_full hP hQ hpq F hf]
    exact (turn hP hQ hpq G).property.2.subset
  by_cases hg : G.val = P
  · left
    change (turn hP hQ hpq F).val ⊆ (turn hP hQ hpq G).val
    rw [turn_full hP hQ hpq G hg]
    exact (turn hP hQ hpq F).property.2.subset
  change (turn hP hQ hpq F).val ⊆ (turn hP hQ hpq G).val ∨
    (turn hP hQ hpq G).val ⊆ (turn hP hQ hpq F).val
  rw [turn_proper hP hQ hpq F hf,turn_proper hP hQ hpq G hg]
  exact h.symm.imp (fun x => antitone Q x) (fun x => antitone Q x)

/-- Direct preimage of a maximal chain under the inverse correspondence. -/
def lift (c : Flag (ExposedFace P)) : Flag (ExposedFace Q) where
  carrier := {y | turn hQ hP hqp y ∈ c}
  Chain' := by
    intro x hx y hy _
    have h := comparable hP hQ hpq _ _ (c.le_or_le hx hy)
    simpa only [invol hQ hP hqp hpq] using h
  max_chain' := by
    intro T hT hsub
    refine Subset.antisymm hsub ?_
    intro x hx
    apply Flag.mem_iff_forall_le_or_ge.mpr
    intro y hy
    have hy' : turn hP hQ hpq y ∈ T := hsub (show
        turn hQ hP hqp (turn hP hQ hpq y) ∈ c by
      rw [invol hP hQ hpq hqp]
      exact hy)
    simpa only [invol hP hQ hpq hqp] using comparable hQ hP hqp _ _ (hT.total hx hy')

theorem lift_lift (c : Flag (ExposedFace P)) :
    lift hQ hP hqp hpq (lift hP hQ hpq hqp c) = c := by
  apply SetLike.ext
  intro x
  change turn hQ hP hqp (turn hP hQ hpq x) ∈ c ↔ _
  rw [invol hP hQ hpq hqp]

def equiv : Flag (ExposedFace P) ≃ Flag (ExposedFace Q) where
  toFun := lift hP hQ hpq hqp
  invFun := lift hQ hP hqp hpq
  left_inv := lift_lift hP hQ hpq hqp
  right_inv := lift_lift hQ hP hqp hpq

end PolarFlags

theorem polar_flags {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P Q : Set E}
    (hP : (0:E) ∈ interior P) (hQ : (0:E) ∈ interior Q)
    (hpq : Makai.polar P = Q) (hqp : Makai.polar Q = P) :
    Nat.card (Flag (ExposedFace P)) = Nat.card (Flag (ExposedFace Q)) :=
  Nat.card_congr (PolarFlags.equiv hP hQ hpq hqp)

#print axioms PolarFlags.dual_dual
#print axioms PolarFlags.equiv
#print axioms polar_flags
end Winter





