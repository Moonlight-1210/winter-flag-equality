import WinterStarRetract

/-! Explicit affine coordinates for the free sum of equal-dimensional
simplices. The bottom vertices are the standard basis vectors, and each
other vertex is minus the indicator of its block of coordinates. -/
noncomputable section
open scoped Classical
open Set AffineExtension
namespace Winter.Cloud.StarData
variable {L : Type*} {A : Cloud L} {S F : Finset L}

def axis (i : F) : F → ℝ := fun j => if j = i then 1 else 0

def negative (D : StarData A S F) (x : L) : F → ℝ :=
  fun i => if D.p i = x then -1 else 0

def standard (D : StarData A S F) : Set (F → ℝ) :=
  convexHull ℝ (range (axis (F := F)) ∪ D.negative '' (↑(S \ F) : Set L))

theorem negative_eq (D : StarData A S F) (x : L) :
    D.negative x = -∑ i : F with D.p i.val = x, axis i := by
  ext j
  rw [Pi.neg_apply,Finset.sum_apply]
  simp [axis,negative]
  split <;> norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P S F : Finset E} {x y : E} (D : (polytope P).StarData S F)

theorem common_vector (hx : x ∈ S \ F) (hy : y ∈ S \ F) :
    ∑ i ∈ D.block x, i = ∑ i ∈ D.block y, i := by
  by_contra hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.mpr hn)
  have hv : (fun z => l z) ∈ (polytope P).V := ⟨l,0,by simp⟩
  rw [map_sub,map_sum,map_sum,D.same_sum hx hy hv,sub_self] at hl
  exact zero_ne_one hl

theorem common_center :
    ∃ c : E, ∀ x ∈ S \ F, ∑ i ∈ D.block x, (i-c) = 0 := by
  obtain ⟨y,hy⟩ := Finset.sdiff_nonempty.mpr D.star.facet.2.1.2
  have hp : (0:ℝ) < (D.block y).card := by rw [D.block_card hy]; positivity
  refine ⟨((D.block y).card : ℝ)⁻¹ • ∑ i ∈ D.block y, i,?_⟩
  intro x hx
  rw [Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,
    D.common_vector hx hy,D.same_card hx hy,smul_inv_smul₀ hp.ne',sub_self]

theorem coordinates :
    ∃ r : E →ᵃ[ℝ] (F → ℝ), (∀ i : F, r i = axis i) ∧
      ∀ x ∈ S \ F, r x = D.negative x := by
  obtain ⟨g,hg,h0,h1⟩ := D.two D.star.facet
  have h (i : F) : ∃ l : E →ₗ[ℝ] ℝ, ∃ c : ℝ, ∀ z, D.r i z - g z = l z + c :=
    (polytope P).V.sub_mem (D.bary i i.property).1 hg
  choose l c e using h
  let r : E →ᵃ[ℝ] (F → ℝ) :=
    { toFun := fun z i => D.r i z - g z
      linear := LinearMap.pi l
      map_vadd' := by
        intro z v
        ext i
        simp only [vadd_eq_add,Pi.add_apply,LinearMap.pi_apply,e,map_add,add_assoc] }
  refine ⟨r,?_,?_⟩
  · intro i
    ext j
    change D.r j i - g i = _
    simp [axis,h0 _ i.property,(D.bary j j.property).2.2 _ i.property]
  intro x hx
  ext i
  change D.r i x - g x = _
  rw [D.value _ i.property _ hx,h1 _ (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2]
  unfold negative
  split <;> norm_num

def fromBasis (c : E) (F : Finset E) : (F → ℝ) →ᵃ[ℝ] E :=
  { toFun := fun u => (∑ i : F, u i • (i.val - c)) + c
    linear := ∑ i : F, (LinearMap.proj (φ := fun _ : F => ℝ) i).smulRight (i.val-c)
    map_vadd' := by
      intro u v
      simp only [vadd_eq_add,Pi.add_apply,add_smul,Finset.sum_add_distrib,add_assoc,
        LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply] }

theorem fromBasis_axis (c : E) (i : F) : fromBasis c F (axis i) = i := by
  change (∑ j : F, axis i j • (j.val - c)) + c = i.val
  simp [axis,ite_smul]

theorem fromBasis_negative {c : E} (hx : x ∈ S \ F)
    (hc : ∑ i ∈ D.block x, (i-c) = 0) : fromBasis c F (D.negative x) = x := by
  rw [D.block_eq hx,Finset.sum_insert
    (fun h => (Finset.mem_sdiff.mp hx).2 (D.group_sub _ h))] at hc
  change (∑ i : F, D.negative x i • (i.val - c)) + c = x
  have e : ∑ i : F, D.negative x i • (i.val - c) = -∑ i ∈ D.group x, (i-c) := by
    unfold negative
    rw [Finset.sum_coe_sort F (fun i => (if D.p i = x then (-1:ℝ) else 0) • (i-c))]
    rw [group,Finset.sum_filter,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  rw [e,← eq_neg_of_add_eq_zero_left hc,sub_add_cancel]

theorem model :
    ∃ (r : E →ᵃ[ℝ] (F → ℝ)) (s : (F → ℝ) →ᵃ[ℝ] E),
      (∀ i : F, r i = axis i) ∧ (∀ x ∈ S \ F, r x = D.negative x) ∧
      r '' convexHull ℝ (S : Set E) = D.standard ∧
      s '' D.standard = convexHull ℝ (S : Set E) ∧
      (∀ z ∈ convexHull ℝ (S : Set E), s (r z) = z) ∧
      ∀ u ∈ D.standard, r (s u) = u := by
  obtain ⟨c,hc⟩ := D.common_center
  obtain ⟨r,hr,ht⟩ := D.coordinates
  let s := fromBasis c F
  have eh : r '' convexHull ℝ (S : Set E) = D.standard := by
    rw [AffineMap.image_convexHull,standard]
    congr 1
    ext u
    constructor
    · rintro ⟨z,hz,rfl⟩
      by_cases h : z ∈ F
      · exact Or.inl ⟨⟨z,h⟩,(hr _).symm⟩
      have hm := Finset.mem_sdiff.mpr ⟨show z ∈ S from hz,h⟩
      exact Or.inr ⟨z,hm,(ht z hm).symm⟩
    rintro (⟨i,rfl⟩|⟨x,hx,rfl⟩)
    · exact ⟨i,D.star.facet.1.1 i.property,hr i⟩
    exact ⟨x,(Finset.mem_sdiff.mp hx).1,ht x hx⟩
  have e (z) (hz : z ∈ (S : Set E)) : (s.comp r) z = z := by
    rw [AffineMap.comp_apply]
    by_cases h : z ∈ F
    · rw [hr ⟨z,h⟩]
      exact fromBasis_axis _ _
    have hm := Finset.mem_sdiff.mpr ⟨show z ∈ S from hz,h⟩
    rw [ht z hm]
    exact D.fromBasis_negative hm (hc z hm)
  have ep : ∀ z ∈ convexHull ℝ (S : Set E), s (r z) = z := fixes_hull _ e
  refine ⟨r,s,hr,ht,eh,?_,ep,?_⟩
  · rw [← eh,Set.image_image]
    exact (Set.image_congr ep).trans (Set.image_id _)
  rw [← eh]
  rintro _ ⟨z,hz,rfl⟩
  rw [ep _ hz]

theorem actual_model {P F : Finset E} (h : (polytope P).SimplexStar (vertices P) F)
    (ht : (polytope P).TwoLevel (vertices P)) :
    ∃ (D : (polytope P).StarData (vertices P) F)
      (r : E →ᵃ[ℝ] (F → ℝ)) (s : (F → ℝ) →ᵃ[ℝ] E),
      r '' convexHull ℝ (P : Set E) = D.standard ∧
      s '' D.standard = convexHull ℝ (P : Set E) ∧
      (∀ z ∈ convexHull ℝ (P : Set E), s (r z) = z) ∧
      ∀ u ∈ D.standard, r (s u) = u := by
  obtain ⟨D⟩ := h.data ht
  obtain ⟨r,s,_,_,h1,h2,h3,h4⟩ := D.model
  rw [vertices_hull] at h1 h2 h3
  exact ⟨D,r,s,h1,h2,h3,h4⟩

#print axioms common_center
#print axioms model
#print axioms actual_model
end Winter.Cloud.StarData
