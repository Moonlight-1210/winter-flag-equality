import WinterIntrinsicBound
import WinterHamming

/-!
The free sum of two k-simplices with the same barycentre, coordinatized by
an affine basis and a single extra point. The examples attain the general
two-level extension bound already with only d+2 vertices.
-/
noncomputable section
open scoped Classical
open Set Module
namespace Winter.Circuit
variable {I : Type*} [Fintype I]
abbrev Space (I : Type*) := (I → ℝ) × (I → ℝ)

def p : Option I → Space I
  | none => 0
  | some i => (Pi.single i 1,0)
def q : Option I → Space I
  | none => (1,-1)
  | some i => (0,Pi.single i 1)

def points (I : Type*) [Fintype I] : Finset (Space I) :=
  Finset.univ.image p ∪ Finset.univ.image q

theorem mem {x : Space I} : x ∈ points I ↔ (∃ i, p i = x) ∨ (∃ j, q j = x) := by
  simp [points]

theorem pmem (i : Option I) : p i ∈ points I := mem.mpr (.inl ⟨i,rfl⟩)
theorem qmem (i : Option I) : q i ∈ points I := mem.mpr (.inr ⟨i,rfl⟩)

theorem balance {u : Space I → ℝ} (hu : u ∈ affineSpace (Space I)) :
    ∑ i, u (p i) = ∑ i, u (q i) := by
  have e : ∑ i : Option I, p i = ∑ i : Option I, q i := by
    rw [Fintype.sum_option,Fintype.sum_option]
    ext i <;> simp [p,q,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  obtain ⟨l,c,he⟩ := hu
  simp only [he,Finset.sum_add_distrib,← map_sum,e]

def form (a b : I → ℝ) : Space I →ₗ[ℝ] ℝ where
  toFun x := (∑ i, x.1 i * a i) + ∑ i, x.2 i * b i
  map_add' := by
    intro x y
    simp [add_mul,Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro c x
    simp [mul_add,Finset.mul_sum,mul_assoc]

theorem prescribe (a b : Option I → ℝ) (h : ∑ i, a i = ∑ i, b i) :
    ∃ u ∈ affineSpace (Space I), (∀ i, u (p i) = a i) ∧ ∀ i, u (q i) = b i := by
  let l := form (fun i => a (some i) - a none) (fun i => b (some i) - a none)
  let u (x : Space I) := l x + a none
  have hu : u ∈ affineSpace (Space I) := ⟨l,a none,fun _ => rfl⟩
  have hp (i) : u (p i) = a i := by
    cases i <;> simp [u,l,p,form,Pi.single_apply]
  have hq (i) : u (q (some i)) = b (some i) := by
    simp [u,l,q,form,Pi.single_apply]
  refine ⟨u,hu,hp,?_⟩
  rintro (_|i)
  · have e := balance hu
    simp only [hp,Fintype.sum_option,hq] at e h
    linarith
  exact hq i

theorem pair (i j : Option I) :
    ∃ u ∈ affineSpace (Space I),
      (∀ k, u (p k) = if k = i then 1 else 0) ∧
      ∀ k, u (q k) = if k = j then 1 else 0 :=
  prescribe _ _ (by simp)

theorem peak {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Finset E} {x : E} (hx : x ∈ T) {u : E → ℝ} (hu : u ∈ affineSpace E)
    (hp : u x = 2) (hm : ∀ y ∈ T, y ≠ x → u y ≤ 1) : x ∈ vertices T := by
  by_contra hn
  obtain ⟨l,c,e⟩ := hu
  have h : convexHull ℝ (vertices T : Set E) ⊆ {y | l y ≤ 1-c} := by
    apply convexHull_min _ (convex_halfSpace_le l.isLinear _)
    intro y hy
    exact le_sub_iff_add_le.mpr ((e y).symm.trans_le (hm y
      (extremePoints_convexHull_subset (mem_vertices.mp hy)) (by rintro rfl; exact hn hy)))
  rw [vertices_hull] at h
  have hh : l x ≤ 1-c := h (subset_convexHull ℝ _ hx)
  linarith [e x]

variable [Nonempty I]

theorem vertices_eq : vertices (points I) = points I := by
  apply Finset.Subset.antisymm
  · exact fun _ hx => extremePoints_convexHull_subset (mem_vertices.mp hx)
  obtain ⟨a⟩ := (inferInstance : Nonempty I)
  intro x hx
  rcases mem.mp hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · obtain ⟨u,hu,hp,hq⟩ := pair i none
    obtain ⟨v,hv,gp,gq⟩ := pair i (some a)
    apply peak hx ((affineSpace _).add_mem hu hv) (by norm_num [hp,gp])
    intro y hy ne
    rcases mem.mp hy with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · simp [hp,gp,show j ≠ i by rintro rfl; exact ne rfl]
    cases j <;> simp [hq,gq]
    split <;> norm_num
  obtain ⟨u,hu,hp,hq⟩ := pair none i
  obtain ⟨v,hv,gp,gq⟩ := pair (some a) i
  apply peak hx ((affineSpace _).add_mem hu hv) (by norm_num [hq,gq])
  intro y hy ne
  rcases mem.mp hy with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · cases j <;> simp [hp,gp]
    split <;> norm_num
  simp [hq,gq,show j ≠ i by rintro rfl; exact ne rfl]


omit [Nonempty I] in
theorem missing {F : Finset (Space I)}
    (h : (polytope (points I)).Ex F (points I)) (hst : F ⊂ points I) :
    (∃ i, p i ∉ F) ∧ ∃ j, q j ∉ F := by
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hst.2
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨_,_,u,hu,hz,hp⟩ := h
  have hn (y) (hy : y ∈ points I) : 0 ≤ u y :=
    if he : y ∈ F then (hz y he).ge else (hp y hy he).le
  have e := balance hu
  have pos : 0 < ∑ i, u (p i) := by
    rcases mem.mp hx with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact Finset.sum_pos' (fun k _ => hn _ (pmem k))
        ⟨i,Finset.mem_univ _,hp _ (pmem i) hxf⟩
    rw [e]
    exact Finset.sum_pos' (fun k _ => hn _ (qmem k))
      ⟨j,Finset.mem_univ _,hp _ (qmem j) hxf⟩
  constructor
  · by_contra! hh
    exact pos.ne' (Finset.sum_eq_zero fun k _ => hz _ (hh k))
  by_contra! hh
  exact pos.ne' (e.trans (Finset.sum_eq_zero fun k _ => hz _ (hh k)))

theorem twoLevel : (polytope (points I)).TwoLevel (vertices (points I)) := by
  rw [vertices_eq]
  intro F hf
  obtain ⟨⟨i,hi⟩,j,hj⟩ := missing hf.1 hf.2.1
  obtain ⟨u,hu,hp,hq⟩ := pair i j
  have hz (x) (hx : x ∈ F) : u x = 0 := by
    rcases mem.mp (hf.1.1 hx) with ⟨k,rfl⟩|⟨k,rfl⟩
    · exact (hp k).trans (if_neg (by rintro rfl; exact hi hx))
    exact (hq k).trans (if_neg (by rintro rfl; exact hj hx))
  have hb (x) (hx : x ∈ points I) : u x = 0 ∨ u x = 1 := by
    rcases mem.mp hx with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [hp]; split <;> simp
    rw [hq]; split <;> simp
  have hsub : F ⊆ (points I).filter (fun x => u x = 0) :=
    fun _ hx => Finset.mem_filter.mpr ⟨hf.1.1 hx,hz _ hx⟩
  obtain ⟨x,hx⟩ := hf.1.2.1
  have he := (polytope (points I)).zeros (show u ∈ (polytope (points I)).V from hu)
    (fun y hy => (hb y hy).elim (fun h => h.ge) (fun h => zero_le_one.trans h.ge))
    (hf.1.1 hx) (hz _ hx)
  have hi' : u (p i) = 1 := by simp [hp]
  have hm := hf.2.2 _ he hsub ⟨he.1,fun h =>
    one_ne_zero (hi'.symm.trans (Finset.mem_filter.mp (h (pmem i))).2)⟩
  exact ⟨u,hu,hz,fun y hy hn => (hb y hy).resolve_left fun hy' =>
    hn (hm (Finset.mem_filter.mpr ⟨hy,hy'⟩))⟩

def base (I : Type*) [Fintype I] : Finset (Space I) :=
  (Finset.univ.image fun i : I => p (some i)) ∪ (Finset.univ.image fun i : I => q (some i))

theorem facet : (polytope (points I)).MaxFace (base I) (vertices (points I)) := by
  rw [vertices_eq]
  obtain ⟨a⟩ := (inferInstance : Nonempty I)
  obtain ⟨u,hu,hp,hq⟩ := pair (I := I) none none
  have hm (x : Space I) : x ∈ base I ↔ (∃ i : I, p (some i) = x) ∨
      (∃ j : I, q (some j) = x) := by simp [base]
  have hf : base I ⊆ points I := by
    intro x hx
    rcases (hm x).mp hx with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact pmem _
    exact qmem _
  have hz (x) (hx : x ∈ base I) : u x = 0 := by
    rcases (hm x).mp hx with ⟨i,rfl⟩ | ⟨j,rfl⟩ <;> simp [hp,hq]
  have hs : base I ⊂ points I := ⟨hf,fun h => by
    have e := hz _ (h (pmem none))
    simp [hp] at e⟩
  refine ⟨⟨hf,⟨_,(hm _).mpr (.inl ⟨a,rfl⟩)⟩,u,hu,hz,?_⟩,hs,?_⟩
  · intro x hx hn
    rcases mem.mp hx with ⟨(_|i),rfl⟩|⟨(_|j),rfl⟩
    · simp [hp]
    · exact (hn ((hm _).mpr (.inl ⟨i,rfl⟩))).elim
    · simp [hq]
    exact (hn ((hm _).mpr (.inr ⟨j,rfl⟩))).elim
  intro G hg hfg hst
  obtain ⟨⟨(_|i),hi⟩,(_|j),hj⟩ := missing hg hst
  · intro x hx
    rcases mem.mp (hg.1 hx) with ⟨(_|i),rfl⟩ | ⟨(_|j),rfl⟩
    · exact (hi hx).elim
    · exact (hm _).mpr (.inl ⟨i,rfl⟩)
    · exact (hj hx).elim
    exact (hm _).mpr (.inr ⟨j,rfl⟩)
  · exact (hj (hfg ((hm _).mpr (.inr ⟨j,rfl⟩)))).elim
  all_goals exact (hi (hfg ((hm _).mpr (.inl ⟨i,rfl⟩)))).elim



omit [Nonempty I] in
theorem spanning : affineSpan ℝ (points I : Set (Space I)) = ⊤ := by
  let V := vectorSpan ℝ (points I : Set (Space I))
  have h0 : (0 : Space I) ∈ points I := pmem none
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Space I) (Space I) (s := (points I : Set (Space I))) ⟨0,h0⟩]
  apply top_unique
  intro x _
  have h {y : Space I} (hy : y ∈ points I) : y ∈ V := by
    simpa [vsub_eq_sub] using
      (vsub_mem_vectorSpan ℝ (s := (points I : Set (Space I))) hy h0)
  have e : x = (∑ i, x.1 i • p (some i)) + ∑ i, x.2 i • q (some i) := by
    ext i <;> simp [p,q,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  rw [e]
  exact V.add_mem (V.sum_mem fun i _ => V.smul_mem _ (h (pmem _)))
    (V.sum_mem fun i _ => V.smul_mem _ (h (qmem _)))

theorem size : (vertices (points I)).card = 2 * Fintype.card I + 2 := by
  rw [vertices_eq]
  have ip : Function.Injective (p (I := I)) := by
    intro i j h
    obtain ⟨u,_,hu,_⟩ := pair i none
    by_contra he
    have g := congrArg u h
    simp [hu,Ne.symm he] at g
  have iq : Function.Injective (q (I := I)) := by
    intro i j h
    obtain ⟨u,_,_,hu⟩ := pair none i
    by_contra he
    have g := congrArg u h
    simp [hu,Ne.symm he] at g
  have hd : Disjoint (Finset.univ.image (p (I := I))) (Finset.univ.image q) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp hy
    obtain ⟨k,hk⟩ := exists_ne j
    obtain ⟨u,_,hp,hq⟩ := pair i k
    have g := congrArg u h
    simp [hp,hq,Ne.symm hk] at g
  rw [points,Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ ip,
    Finset.card_image_of_injective _ iq,Finset.card_univ,Fintype.card_option]
  omega

theorem exact_bound (a : ℝ) :
    (polytope (points I)).LiftBound (vertices (points I)) (base I) a ↔
    (Fintype.card I : ℝ) ≤ a := by
  constructor
  · intro h
    let u : Space I → ℝ := form (fun _ => 1) (fun _ => -1)
    have hu : u ∈ affineSpace (Space I) := ⟨form _ _,0,fun _ => (add_zero _).symm⟩
    have hp (i : I) : u (p (some i)) = 1 := by simp [p,u,form,Pi.single_apply]
    have hq (i : I) : u (q (some i)) = -1 := by simp [q,u,form,Pi.single_apply]
    have hb (x) (hx : x ∈ base I) : |u x| ≤ 1 := by
      simp only [base,Finset.mem_union,Finset.mem_image] at hx
      rcases hx with ⟨i,_,rfl⟩|⟨i,_,rfl⟩ <;> simp [hp,hq]
    obtain ⟨v,hv,he,hm⟩ := h u hu hb
    have ep (i : I) : v (p (some i)) = 1 :=
      (he _ (by simp [base])).trans (hp i)
    have eq (i : I) : v (q (some i)) = -1 :=
      (he _ (by simp [base])).trans (hq i)
    have e := balance hv
    rw [vertices_eq] at hm
    simp [Fintype.sum_option,ep,eq] at e
    linarith [(abs_le.mp (hm _ (pmem none))).1,(abs_le.mp (hm _ (qmem none))).2]
  intro ha u hu hb
  obtain ⟨v,hv,he,hm⟩ := twoLevel.extension_bound .root facet.1 hu hb
  have hr := rank_le_direction (points I) (T := vertices (points I))
    (by rw [vertices_eq]; exact ⟨_,pmem none⟩)
  have ht := hr.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  rw [finrank_prod,finrank_pi] at ht
  have hc : 0 < Fintype.card I := Fintype.card_pos
  refine ⟨v,hv,he,fun x hx => (hm x hx).trans ((max_le_iff.mpr ⟨?_,?_⟩).trans ha)⟩
  · exact_mod_cast hc
  exact_mod_cast (show ((polytope (points I)).rankV (vertices (points I)) - 1) / 2 ≤
    Fintype.card I by omega)

#print axioms vertices_eq
#print axioms twoLevel
#print axioms facet
#print axioms spanning
#print axioms size
#print axioms exact_bound
end Winter.Circuit
