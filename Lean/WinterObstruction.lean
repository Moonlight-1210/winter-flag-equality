import WinterFaces

/-!
The obstruction from a pair of parallelograms in complementary directions.
The metric estimates use only a six-point affine dependence.
-/
noncomputable section
open scoped Classical
open Set AffineExtension
namespace Winter.Obstruction
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {K F : Set D} {u : D → ℝ}

/-- The exposed face carries a binary pattern on four points. The sum of
the two prescribed rises reappears as a single difference on the body. -/
structure Certificate (K F : Set D) (u : D → ℝ) : Prop where
  exposed : IsExposed ℝ K F
  affine : u ∈ affineSpace D
  effect : ∀ z ∈ F, u z ∈ Icc (0:ℝ) 1
  pattern : ∃ x ∈ K, ∃ y ∈ K, ∃ p ∈ F, ∃ q ∈ F, ∃ r ∈ F, ∃ s ∈ F,
    x - y = (p - q) + (r - s) ∧ u p = 1 ∧ u q = 0 ∧ u r = 1 ∧ u s = 0

private theorem relation {v : D → ℝ} (hv : v ∈ affineSpace D) {x y p q r s : D}
    (h : x-y = (p-q) + (r-s)) :
    v x - v y = (v p - v q) + (v r - v s) := by
  obtain ⟨l,c,hl⟩ := hv
  have he := congrArg l h
  simp only [map_sub,map_add] at he
  simp only [hl]
  linarith

theorem Certificate.error_bound (h : Certificate K F u) {v : D → ℝ}
    (hv : v ∈ affineSpace D) (hb : ∀ z ∈ K, v z ∈ Icc (0:ℝ) 1)
    {ε : ℝ} (he : ∀ z ∈ F, |v z-u z| ≤ ε) : 1/4 ≤ ε := by
  obtain ⟨x,hx,y,hy,p,hp,q,hq,r,hr,s,hs,hrel,hp',hq',hr',hs'⟩ := h.pattern
  linarith [relation hv hrel,(hb x hx).2,(hb y hy).1,
    (abs_le.mp (he p hp)).1,(abs_le.mp (he q hq)).2,
    (abs_le.mp (he r hr)).1,(abs_le.mp (he s hs)).2]

theorem Certificate.norm_bound (h : Certificate K F u) {v : D → ℝ}
    (hv : v ∈ affineSpace D) (he : ∀ z ∈ F, v z = 2*u z-1)
    {t : ℝ} (hb : ∀ z ∈ K, |v z| ≤ t) : 2 ≤ t := by
  obtain ⟨x,hx,y,hy,p,hp,q,hq,r,hr,s,hs,hrel,hp',hq',hr',hs'⟩ := h.pattern
  linarith [relation hv hrel,(abs_le.mp (hb x hx)).2,(abs_le.mp (hb y hy)).1,
    he p hp,he q hq,he r hr,he s hs]

theorem Certificate.not_extends (h : Certificate K F u) : ¬ ExtendsEffects K := by
  intro he
  obtain ⟨_,_,_,_,p,hp,_⟩ := h.pattern
  obtain ⟨v,hv,hv',hb⟩ := he.ambient h.exposed ⟨p,hp⟩ h.affine h.effect
  have hi := h.error_bound hv hb (ε := 0) (by intro z hz; simp [hv' z hz])
  norm_num at hi

/-- Exact optimum when the centered test function already has an extension
of norm at most two. Both optima are attained. -/
theorem Certificate.optima (h : Certificate K F u) {w : D → ℝ}
    (hw : w ∈ affineSpace D) (he : ∀ z ∈ F, w z = 2*u z-1)
    (hb : ∀ z ∈ K, |w z| ≤ 2) :
    IsLeast {t : ℝ | ∃ v ∈ affineSpace D, (∀ z ∈ F, v z = 2*u z-1) ∧
      ∀ z ∈ K, |v z| ≤ t} 2 ∧
    IsLeast {ε : ℝ | ∃ v ∈ affineSpace D, (∀ z ∈ K, v z ∈ Icc (0:ℝ) 1) ∧
      ∀ z ∈ F, |v z - u z| ≤ ε} (1/4) := by
  refine ⟨⟨⟨w,hw,he,hb⟩,?_⟩,⟨?_,?_⟩⟩
  · rintro t ⟨v,hv,hv',hb'⟩
    exact h.norm_bound hv hv' hb'
  · have hc : (fun _ : D => (1/2:ℝ)) ∈ affineSpace D := ⟨0,1/2,by simp⟩
    refine ⟨_,(affineSpace D).add_mem hc ((affineSpace D).smul_mem (1/4:ℝ) hw),?_,?_⟩
    · intro z hz
      change 0 ≤ 1/2 + 1/4*w z ∧ 1/2 + 1/4*w z ≤ 1
      constructor <;> linarith [(abs_le.mp (hb z hz)).1,(abs_le.mp (hb z hz)).2]
    intro z hz
    change |1/2 + 1/4*w z - u z| ≤ 1/4
    rw [he z hz,abs_le]
    constructor <;> linarith [(h.effect z hz).1,(h.effect z hz).2]
  rintro ε ⟨v,hv,hb',hv'⟩
  exact h.error_bound hv hb' hv'

/-- Four vectors in cyclic order. The first and third form one
parallelogram based at o, the second and fourth form the other. -/
def corners (o : D) (e : Fin 4 → D) : Finset D :=
  {o,e 0 + o,e 1 + o,e 2 + o,e 3 + o,e 0 + e 2 + o,e 1 + e 3 + o}

def rim (o : D) (e : Fin 4 → D) : Finset D :=
  {e 1 + o,e 2 + o,e 0 + e 2 + o,e 1 + e 3 + o}

def squares (o : D) (e : Fin 4 → D) : Set D :=
  convexHull ℝ (corners o e : Set D)

def stabC4 : Set (Fin 4 → ℝ) := squares 0 (Pi.basisFun ℝ (Fin 4))

private theorem interpolate {e : Fin 4 → D} (hi : LinearIndependent ℝ e)
    (a : Fin 4 → ℝ) : ∃ l : D →ₗ[ℝ] ℝ, ∀ i, l (e i) = a i := by
  obtain ⟨l,hl⟩ := ((Finsupp.linearCombination ℝ a).comp hi.repr).exists_extend
  refine ⟨l,fun i => ?_⟩
  let x : Submodule.span ℝ (range e) := ⟨e i,Submodule.subset_span (mem_range_self _)⟩
  have h := LinearMap.congr_fun hl x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hi.repr_eq_single i x rfl,
    Finsupp.linearCombination_single,one_smul] at h
  exact h

variable [FiniteDimensional ℝ D] {S : Finset D} {o : D} {e : Fin 4 → D}

theorem rim_exposed (hi : LinearIndependent ℝ e) (o : D) :
    IsExposed ℝ (squares o e) (convexHull ℝ (rim o e : Set D)) := by
  obtain ⟨l,hl⟩ := interpolate hi ![0,1,1,0]
  apply exposed_of_cloud_ex (S := corners o e)
  refine ⟨?_,⟨e 1 + o,by simp [rim]⟩,fun x => 1 + l o - l x,
    ⟨-l,1 + l o,by intro x; simp; ring⟩,?_,?_⟩
  · intro x hx
    simp only [rim,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [corners]
  · intro x hx
    simp only [rim,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [hl]
  intro x hx hn
  simp only [corners,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [rim] at hn <;> simp [hl]

/-- No choice of facets or full-dimensional chart for the outer body is
needed. The exposed face may be the whole polytope. -/
theorem squares_certificate (hi : LinearIndependent ℝ e)
    (hf : IsExposed ℝ (convexHull ℝ (S : Set D)) (squares o e)) :
    ∃ u, Certificate (convexHull ℝ (S : Set D)) (convexHull ℝ (rim o e : Set D)) u ∧
      ∀ z ∈ squares o e, |2*u z - 1| ≤ 2 := by
  obtain ⟨l,hl⟩ := interpolate hi ![1,1/2,-1/2,-1]
  let u (z : D) := l z + (1/2 - l o)
  have hu : u ∈ affineSpace D := ⟨l,_,fun _ => rfl⟩
  have h1 : u (e 1 + o) = 1 := by simp [u,hl]; ring
  have h2 : u (e 2 + o) = 0 := by simp [u,hl]; ring
  have h3 : u (e 0 + e 2 + o) = 1 := by simp [u,hl]; ring
  have h4 : u (e 1 + e 3 + o) = 0 := by simp [u,hl]; ring
  refine ⟨u,⟨exposed_trans hf (rim_exposed hi o),hu,(effect_on_hull hu).mp ?_,?_⟩,?_⟩
  · intro x hx
    simp only [rim,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [h1,h2,h3,h4]
  · refine ⟨e 0 + o,hf.subset (subset_convexHull ℝ _ (show e 0 + o ∈ corners o e by
      simp [corners])),e 3 + o,hf.subset (subset_convexHull ℝ _ (show e 3 + o ∈ corners o e by
      simp [corners])),e 0 + e 2 + o,subset_convexHull ℝ _ (show e 0 + e 2 + o ∈ rim o e by
      simp [rim]),e 2 + o,subset_convexHull ℝ _ (show e 2 + o ∈ rim o e by simp [rim]),
      e 1 + o,subset_convexHull ℝ _ (show e 1 + o ∈ rim o e by simp [rim]),
      e 1 + e 3 + o,subset_convexHull ℝ _ (show e 1 + e 3 + o ∈ rim o e by simp [rim]),
      by abel,h3,h2,h1,h4⟩
  let v (z : D) := (2*u z + 1)/4
  have hv : v ∈ affineSpace D := by
    refine ⟨(1/2 : ℝ) • l,(2*(1/2 - l o) + 1)/4,?_⟩
    intro z
    simp [v,u]
    ring
  have hb : Effect (corners o e) v := by
    intro z hz
    simp only [corners,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [v,u,hl] <;> constructor <;> linarith
  intro z hz
  obtain ⟨ha,hb'⟩ := (effect_on_hull hv).mp hb z hz
  dsimp [v] at ha hb'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem not_extends_squares (hi : LinearIndependent ℝ e)
    (hf : IsExposed ℝ (convexHull ℝ (S : Set D)) (squares o e)) :
    ¬ ExtendsEffects (convexHull ℝ (S : Set D)) := by
  obtain ⟨_,h,_⟩ := squares_certificate hi hf
  exact h.not_extends

/-- The two constants are sharp for the particular test function on
the hull of the two parallelograms itself. -/
theorem squares_optima (o : D) (hi : LinearIndependent ℝ e) :
    let F := convexHull ℝ (rim o e : Set D)
    ∃ u, Certificate (squares o e) F u ∧
      IsLeast {t : ℝ | ∃ v ∈ affineSpace D, (∀ z ∈ F, v z = 2*u z-1) ∧
        ∀ z ∈ squares o e, |v z| ≤ t} 2 ∧
      IsLeast {ε : ℝ | ∃ v ∈ affineSpace D, (∀ z ∈ squares o e, v z ∈ Icc (0:ℝ) 1) ∧
        ∀ z ∈ F, |v z - u z| ≤ ε} (1/4) := by
  obtain ⟨u,h,hb⟩ := squares_certificate (o := o) (S := corners o e) hi (.refl _)
  have hw : (fun z => 2*u z - 1) ∈ affineSpace D := by
    obtain ⟨l,c,hl⟩ := h.affine
    refine ⟨(2:ℝ) • l,2*c-1,?_⟩
    intro z
    simp [hl]
    ring
  exact ⟨u,h,h.optima hw (fun _ _ => rfl) hb⟩

theorem not_extends_stabC4 : ¬ ExtendsEffects stabC4 :=
  not_extends_squares (S := corners 0 (Pi.basisFun ℝ (Fin 4))) (o := 0)
    (Pi.basisFun ℝ (Fin 4)).linearIndependent (.refl _)

omit [FiniteDimensional ℝ D] in
theorem image_squares {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : U →ᵃ[ℝ] D) (p : U) (a : Fin 4 → U) :
    f '' squares p a = squares (f p) (f.linear ∘ a) := by
  have add (x y : U) : f (x + y) = f.linear x + f y := f.map_vadd y x
  simp only [squares,AffineMap.image_convexHull,corners,Finset.coe_insert,
    Finset.coe_singleton,image_insert_eq,image_singleton,Function.comp_apply,add,map_add]

theorem not_extends_image_stabC4 {f : (Fin 4 → ℝ) →ᵃ[ℝ] D} (hi : Function.Injective f)
    (hf : IsExposed ℝ (convexHull ℝ (S : Set D)) (f '' stabC4)) :
    ¬ ExtendsEffects (convexHull ℝ (S : Set D)) := by
  rw [stabC4,image_squares] at hf
  exact not_extends_squares ((Pi.basisFun ℝ (Fin 4)).linearIndependent.map' f.linear
    (LinearMap.ker_eq_bot.mpr (f.linear_injective_iff.mpr hi))) hf

theorem not_cover_image_stabC4 {f : (Fin 4 → ℝ) →ᵃ[ℝ] D} (hi : Function.Injective f)
    (hf : IsExposed ℝ (convexHull ℝ (S : Set D)) (f '' stabC4)) :
    ¬ (polytope S).model.Cover :=
  fun hc => not_extends_image_stabC4 hi hf ((cover_iff_extendsEffects S).mp hc)

#print axioms Certificate.error_bound
#print axioms Certificate.norm_bound
#print axioms Certificate.optima
#print axioms squares_optima
#print axioms not_extends_stabC4
#print axioms not_extends_image_stabC4
#print axioms not_cover_image_stabC4
end Winter.Obstruction
