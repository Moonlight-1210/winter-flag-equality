import WinterPolytope
import WinterDouble

/-!
Face induction on a finite real convex hull. The cloud uses all its true
vertices. The geometric statements use Mathlib's IsExposed, which does not
enjoy transitivity for arbitrary convex sets.
-/
noncomputable section
open scoped Classical
open AffineExtension Set
namespace Winter
namespace Cloud
variable {L : Type*} {A : Cloud L} {F G E : Finset L}

theorem Ex.trans (h : A.Ex G F) (k : A.Ex F E) : A.Ex G E := by
  by_cases he : E ⊆ F
  · exact (Finset.Subset.antisymm k.1 he) ▸ h
  obtain ⟨hg,hn,u,hu,hz,hp⟩ := h
  obtain ⟨hf,_,v,hv,hw,hq⟩ := k
  obtain ⟨i,_,hi⟩ := (E \ F).exists_max_image (fun j => (1-u j) / v j)
    (Finset.sdiff_nonempty.mpr he)
  let t := (1-u i) / v i
  refine ⟨Finset.Subset.trans hg hf,hn,u + t • v,A.V.add_mem hu (A.V.smul_mem _ hv),?_,?_⟩
  · intro x hx
    simp [hz x hx,hw x (hg hx)]
  intro x hx hng
  by_cases hxf : x ∈ F
  · simpa [hw x hxf] using hp x hxf hng
  have hh : 1-u x ≤ t * v x :=
    (div_le_iff₀ (hq x hx hxf)).mp (hi x (Finset.mem_sdiff.mpr ⟨hx,hxf⟩))
  change 0 < u x + t * v x
  linarith

theorem reached_of_ex {E : Finset L} (hr : A.Reached E) (hf : A.Ex F E) :
    A.Reached F := by
  by_cases he : E ⊆ F
  · exact (Finset.Subset.antisymm he hf.1) ▸ hr
  obtain ⟨G,hg,hfg⟩ := A.over hf ⟨hf.1,he⟩
  obtain ⟨_,hn,u,hu,hz,hp⟩ := hf
  exact reached_of_ex (.step hr hg)
    ⟨hfg,hn,u,hu,hz,fun x hx => hp x (hg.1.1 hx)⟩
termination_by E.card
decreasing_by exact Finset.card_lt_card hg.2.1

theorem reached_iff_ex (hn : A.P.Nonempty) : A.Reached F ↔ A.Ex F A.P := by
  refine ⟨?_,reached_of_ex .root⟩
  intro h
  induction h with
  | root => exact ⟨Finset.Subset.refl _,hn,0,A.V.zero_mem,fun _ _ => rfl,
      fun _ hx hnx => (hnx hx).elim⟩
  | step _ hf ih => exact hf.1.trans ih

end Cloud

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {S T U : Finset D} {F G : Set D}

theorem vertices_hull (S : Finset D) :
    convexHull ℝ (vertices S : Set D) = convexHull ℝ (S : Set D) := by
  have h := closure_convexHull_extremePoints (S.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ (S : Set D))
  have he : (vertices S : Set D) = (convexHull ℝ (S : Set D)).extremePoints ℝ := by
    ext x
    exact mem_vertices
  rw [← he,((vertices S).finite_toSet.isCompact_convexHull ℝ).isClosed.closure_eq] at h
  exact h

/-- Restriction to a maximizing face commutes with taking a finite hull,
even if the list of generators has redundant points. -/
theorem exposed_hull (h : IsExposed ℝ (convexHull ℝ (T : Set D)) F) :
    convexHull ℝ (↑(T.filter (· ∈ F)) : Set D) = F := by
  have hc := h.convex (convex_convexHull ℝ (T : Set D))
  have hk := h.isCompact (T.finite_toSet.isCompact_convexHull ℝ)
  have hs : F.extremePoints ℝ ⊆ (↑(T.filter (· ∈ F)) : Set D) := by
    rw [h.isExtreme.extremePoints_eq]
    exact fun _ hx => Finset.mem_filter.mpr ⟨extremePoints_convexHull_subset hx.2,hx.1⟩
  refine Subset.antisymm (convexHull_min (fun _ hx => (Finset.mem_filter.mp hx).2) hc) ?_
  have ht := closure_convexHull_extremePoints hk hc
  have hf := (T.filter (· ∈ F)).finite_toSet.subset hs
  rw [(hf.isCompact_convexHull ℝ).isClosed.closure_eq] at ht
  exact ht.symm.subset.trans (convexHull_mono hs)

theorem cloud_ex_of_exposed (S : Finset D)
    (h : IsExposed ℝ (convexHull ℝ (T : Set D)) F) (hn : F.Nonempty) :
    (polytope S).Ex (T.filter (· ∈ F)) T := by
  have hf : (T.filter (· ∈ F)).Nonempty := by
    rw [← Finset.coe_nonempty,← convexHull_nonempty_iff (𝕜 := ℝ),exposed_hull h]
    exact hn
  obtain ⟨l,hl⟩ := h hn
  obtain ⟨p,hp⟩ := hn
  have maxp := hp
  rw [hl] at maxp
  refine ⟨Finset.filter_subset _ _,hf,fun x => l p - l x,
    ⟨-l.toLinearMap,l p,by intro x; simp; ring⟩,?_,?_⟩
  · intro x hx
    have hxf := (Finset.mem_filter.mp hx).2
    rw [hl] at hxf
    exact sub_eq_zero.mpr (le_antisymm (hxf.2 p maxp.1) (maxp.2 x hxf.1))
  intro x hx hn'
  have hx' := subset_convexHull ℝ (T : Set D) hx
  apply sub_pos.mpr
  apply lt_of_le_of_ne (maxp.2 x hx')
  intro he
  apply hn'
  refine Finset.mem_filter.mpr ⟨hx,?_⟩
  rw [hl]
  exact ⟨hx',fun y hy => (maxp.2 y hy).trans he.ge⟩

theorem reached_exposed (h : IsExposed ℝ (convexHull ℝ (S : Set D)) F)
    (hn : F.Nonempty) :
    (polytope S).Reached ((vertices S).filter (· ∈ F)) ∧
      convexHull ℝ (↑((vertices S).filter (· ∈ F)) : Set D) = F := by
  rw [← vertices_hull S] at h
  exact ⟨Cloud.reached_of_ex .root (cloud_ex_of_exposed S h hn),exposed_hull h⟩

theorem affine_agree_hull {u v : D → ℝ} (hu : u ∈ affineSpace D) (hv : v ∈ affineSpace D)
    (he : ∀ x ∈ T, u x = v x) : ∀ x ∈ convexHull ℝ (T : Set D), u x = v x := by
  obtain ⟨l,c,hl⟩ := (show ∃ l : D →ₗ[ℝ] ℝ, ∃ c : ℝ, ∀ x, (u-v) x = l x + c
    from (affineSpace D).sub_mem hu hv)
  have hf (x) (hx : x ∈ T) : l x = -c := by
    have hz := hl x
    rw [Pi.sub_apply,he x hx] at hz
    linarith
  have h₁ : convexHull ℝ (T : Set D) ⊆ {x | l x ≤ -c} :=
    convexHull_min (fun x hx => (hf x hx).le) (convex_halfSpace_le l.isLinear _)
  have h₂ : convexHull ℝ (T : Set D) ⊆ {x | -c ≤ l x} :=
    convexHull_min (fun x hx => (hf x hx).ge) (convex_halfSpace_ge l.isLinear _)
  intro x hx
  have he' : l x = -c := le_antisymm (h₁ hx) (h₂ hx)
  have hz := hl x
  rw [Pi.sub_apply,he'] at hz
  linarith

/-- Extension on every nonempty exposed face of the actual convex hull. -/
theorem geometric_extension (hc : (polytope S).model.Cover)
    (h : IsExposed ℝ (convexHull ℝ (S : Set D)) F) (hn : F.Nonempty)
    {u : D → ℝ} (hu : u ∈ affineSpace D) (hb : ∀ x ∈ F, 0 ≤ u x ∧ u x ≤ 1) :
    ∃ v ∈ affineSpace D, (∀ x ∈ F, v x = u x) ∧
      ∀ x ∈ convexHull ℝ (S : Set D), 0 ≤ v x ∧ v x ≤ 1 := by
  rw [← vertices_hull S] at h ⊢
  have he := cloud_ex_of_exposed S h hn
  obtain ⟨v,hv,he',hv'⟩ := Cloud.extend_exposed hc .root he hu
    (fun z hz => hb z (Finset.mem_filter.mp hz).2)
  refine ⟨v,hv,?_,(effect_on_hull hv).mp he'⟩
  have hw := affine_agree_hull hv hu hv'
  rwa [exposed_hull h] at hw

/-- First extend the linear part from the face direction subspace.
This auxiliary extension need not preserve the interval. -/
theorem to_ambient [Nonempty F] (u : (affineSpan ℝ F) →ᵃ[ℝ] ℝ) :
    ∃ v ∈ affineSpace D, ∀ x : affineSpan ℝ F, v x = u x := by
  obtain ⟨l,hl⟩ := u.linear.exists_extend
  obtain ⟨p⟩ := (inferInstance : Nonempty (affineSpan ℝ F))
  refine ⟨fun x => l x + (u p - l p),⟨l,_,fun _ => rfl⟩,?_⟩
  intro x
  have he := LinearMap.congr_fun hl (x -ᵥ p)
  rw [u.linearMap_vsub] at he
  change l ((x : D) - (p : D)) = u x - u p at he
  rw [map_sub] at he
  linarith

/-- The input map lives on the face's own affine span. The output is an
ambient affine function with the same prescribed interval, including a
degenerate interval. -/
theorem intrinsic_extension [Nonempty F] (hc : (polytope S).model.Cover)
    (h : IsExposed ℝ (convexHull ℝ (S : Set D)) F)
    (u : (affineSpan ℝ F) →ᵃ[ℝ] ℝ) {a b : ℝ}
    (hb : ∀ x : F, u ⟨x,mem_affineSpan ℝ x.property⟩ ∈ Icc a b) :
    ∃ v ∈ affineSpace D, (∀ x : F, v x = u ⟨x,mem_affineSpan ℝ x.property⟩) ∧
      ∀ x ∈ convexHull ℝ (S : Set D), v x ∈ Icc a b := by
  obtain ⟨p⟩ := (inferInstance : Nonempty F)
  have hab := (hb p).1.trans (hb p).2
  by_cases he : a = b
  · subst b
    refine ⟨fun _ => a,⟨0,a,by simp⟩,fun x => le_antisymm (hb x).1 (hb x).2,?_⟩
    exact fun _ _ => ⟨le_rfl,le_rfl⟩
  have hd : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne hab he)
  obtain ⟨w,hw,heq⟩ := to_ambient u
  have ca : (fun _ => a) ∈ affineSpace D := ⟨0,a,by simp⟩
  let z : D → ℝ := fun x => (w x - a) / (b-a)
  have hz : z ∈ affineSpace D := by
    have hm := (affineSpace D).smul_mem (b-a)⁻¹ ((affineSpace D).sub_mem hw ca)
    simpa [z,div_eq_inv_mul,Pi.smul_def,Pi.sub_def] using hm
  have hp (x) (hx : x ∈ F) : 0 ≤ z x ∧ z x ≤ 1 := by
    have h₁ : a ≤ w x := (heq ⟨x,mem_affineSpan ℝ hx⟩).symm ▸ (hb ⟨x,hx⟩).1
    have h₂ : w x ≤ b := (heq ⟨x,mem_affineSpan ℝ hx⟩).symm ▸ (hb ⟨x,hx⟩).2
    exact ⟨div_nonneg (sub_nonneg.mpr h₁) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right h₂ a)⟩
  obtain ⟨v,hv,he',hv'⟩ := geometric_extension hc h ⟨p,p.property⟩ hz hp
  refine ⟨(fun _ => a) + (b-a) • v,
    (affineSpace D).add_mem ca ((affineSpace D).smul_mem _ hv),?_,?_⟩
  · intro x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,he' x x.property,z,
      mul_div_cancel₀ _ hd.ne']
    linarith [heq ⟨x,mem_affineSpan ℝ x.property⟩]
  intro x hx
  change a ≤ a + (b-a)*v x ∧ a + (b-a)*v x ≤ b
  constructor <;> linarith [mul_nonneg hd.le (hv' x hx).1,
    mul_le_mul_of_nonneg_left (hv' x hx).2 hd.le]

/-- Condition (E) with intrinsic input maps. -/
def ExtendsEffects (K : Set D) : Prop :=
  ∀ (G : Set D) [Nonempty G], IsExposed ℝ K G →
    ∀ u : (affineSpan ℝ G) →ᵃ[ℝ] ℝ,
    (∀ x : G, u ⟨x,mem_affineSpan ℝ x.property⟩ ∈ Icc (0:ℝ) 1) →
    ∃ v ∈ affineSpace D, (∀ x : G, v x = u ⟨x,mem_affineSpan ℝ x.property⟩) ∧
      ∀ x ∈ K, v x ∈ Icc (0:ℝ) 1

theorem ExtendsEffects.ambient {K : Set D} (he : ExtendsEffects K)
    (h : IsExposed ℝ K F) (hn : F.Nonempty) {u : D → ℝ} (hu : u ∈ affineSpace D)
    (hb : ∀ x ∈ F, u x ∈ Icc (0:ℝ) 1) :
    ∃ v ∈ affineSpace D, (∀ x ∈ F, v x = u x) ∧ ∀ x ∈ K, v x ∈ Icc (0:ℝ) 1 := by
  let _ := hn.to_subtype
  obtain ⟨l,c,hl⟩ := hu
  let a : D →ᵃ[ℝ] ℝ := ⟨u,l,by
    intro x y
    change u (y+x) = l y + u x
    rw [hl,hl,map_add,add_assoc]⟩
  obtain ⟨v,hv,hv',hv''⟩ := he F h (a.comp (affineSpan ℝ F).subtype)
    (fun x => hb x x.property)
  exact ⟨v,hv,fun x hx => hv' ⟨x,hx⟩,hv''⟩

theorem ExtendsEffects.interval {K : Set D} (he : ExtendsEffects K)
    (h : IsExposed ℝ K F) (hn : F.Nonempty) {u : D → ℝ} (hu : u ∈ affineSpace D)
    {a b : ℝ} (hb : ∀ x ∈ F, u x ∈ Icc a b) :
    ∃ v ∈ affineSpace D, (∀ x ∈ F, v x = u x) ∧ ∀ x ∈ K, v x ∈ Icc a b := by
  obtain ⟨p,hp⟩ := hn
  have hab := (hb p hp).1.trans (hb p hp).2
  by_cases he' : a = b
  · subst b
    exact ⟨fun _ => a,⟨0,a,by simp⟩,
      fun x hx => le_antisymm (hb x hx).1 (hb x hx).2,fun _ _ => ⟨le_rfl,le_rfl⟩⟩
  have hd : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne hab he')
  have ca : (fun _ => a) ∈ affineSpace D := ⟨0,a,by simp⟩
  let z : D → ℝ := fun x => (u x - a) / (b-a)
  have hz : z ∈ affineSpace D := by
    have hm := (affineSpace D).smul_mem (b-a)⁻¹ ((affineSpace D).sub_mem hu ca)
    simpa [z,div_eq_inv_mul,Pi.smul_def,Pi.sub_def] using hm
  obtain ⟨v,hv,hv',hv''⟩ := he.ambient h ⟨p,hp⟩ hz (fun x hx =>
    ⟨div_nonneg (sub_nonneg.mpr (hb x hx).1) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right (hb x hx).2 a)⟩)
  refine ⟨(fun _ => a) + (b-a) • v,
    (affineSpace D).add_mem ca ((affineSpace D).smul_mem _ hv),?_,?_⟩
  · intro x hx
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv' x hx,z,mul_div_cancel₀ _ hd.ne']
    ring
  intro x hx
  change a ≤ a + (b-a)*v x ∧ a + (b-a)*v x ≤ b
  constructor <;> linarith [mul_nonneg hd.le (hv'' x hx).1,
    mul_le_mul_of_nonneg_left (hv'' x hx).2 hd.le]

variable [FiniteDimensional ℝ D]

theorem exposed_of_cloud_ex (h : (polytope S).Ex U T) :
    IsExposed ℝ (convexHull ℝ (T : Set D)) (convexHull ℝ (U : Set D)) := by
  obtain ⟨hs,⟨p,hp⟩,u,⟨l,c,hl⟩,hz,hpos⟩ := h
  let g : D →L[ℝ] ℝ := -LinearMap.toContinuousLinearMap l
  let B := {x ∈ convexHull ℝ (T : Set D) | ∀ y ∈ convexHull ℝ (T : Set D), g y ≤ g x}
  have hh : IsExposed ℝ (convexHull ℝ (T : Set D)) B := fun _ => ⟨g,rfl⟩
  have hb : convexHull ℝ (T : Set D) ⊆ {x | -c ≤ l x} := by
    apply convexHull_min _ (convex_halfSpace_ge l.isLinear _)
    intro x hx
    change -c ≤ l x
    by_cases hx' : x ∈ U
    · linarith [hz x hx',hl x]
    linarith [hpos x hx hx',hl x]
  have he : T.filter (· ∈ B) = U := by
    ext x
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hx,hx'⟩
      by_contra hn
      have h' : -l p ≤ -l x := hx'.2 p (subset_convexHull ℝ _ (hs hp))
      linarith [hpos x hx hn,hz p hp,hl x,hl p]
    intro hx
    refine ⟨hs hx,subset_convexHull ℝ _ (hs hx),?_⟩
    intro y hy
    change -l y ≤ -l x
    linarith [hz x hx,hl x,show -c ≤ l y from hb hy]
  have hB : convexHull ℝ (U : Set D) = B := by
    refine Eq.trans ?_ (exposed_hull hh)
    apply congrArg (convexHull ℝ)
    ext x
    rw [← he]
    simp only [Finset.mem_coe,Finset.mem_filter]
  rwa [hB]

/-- Exposed faces are transitive on finite convex hulls. -/
theorem exposed_trans (hf : IsExposed ℝ (convexHull ℝ (S : Set D)) F)
    (hg : IsExposed ℝ F G) : IsExposed ℝ (convexHull ℝ (S : Set D)) G := by
  rcases G.eq_empty_or_nonempty with rfl | hn
  · exact isExposed_empty
  have hf' := cloud_ex_of_exposed S hf (hn.mono hg.subset)
  rw [← exposed_hull hf] at hg
  have h' := exposed_of_cloud_ex ((cloud_ex_of_exposed S hg hn).trans hf')
  rwa [exposed_hull hg] at h'

/-- Coverage on all reached facets is equivalent to surjectivity on
unit-interval effects for every nonempty exposed face of the actual hull. -/
theorem cover_iff_extendsEffects (S : Finset D) :
    (polytope S).model.Cover ↔ ExtendsEffects (convexHull ℝ (S : Set D)) := by
  constructor
  · intro hc G _ h u hb
    exact intrinsic_extension hc h u hb
  intro he F E hr u hu i hi j hj
  let A := polytope S
  obtain ⟨hre,hf⟩ := (show A.Reached E ∧ A.MaxFace F E from hr)
  have ep : A.P.Nonempty := hf.1.2.1.mono (Finset.Subset.trans hf.1.1 (A.inside hre))
  have ho := exposed_of_cloud_ex ((Cloud.reached_iff_ex ep).mp (Cloud.Reached.step hre hf))
  change IsExposed ℝ (convexHull ℝ (vertices S : Set D)) _ at ho
  rw [vertices_hull] at ho
  have hn := (Finset.coe_nonempty.mpr hf.1.2.1).convexHull (𝕜 := ℝ)
  obtain ⟨a,ha,hmin⟩ := F.exists_min_image u hf.1.2.1
  obtain ⟨b,hb,hmax⟩ := F.exists_max_image u hf.1.2.1
  have uu : u ∈ affineSpace D := hu
  have ib (x) (hx : x ∈ convexHull ℝ (F : Set D)) : u x ∈ Icc (u a) (u b) := by
    obtain ⟨l,c,hl⟩ := uu
    have hs : convexHull ℝ (F : Set D) ⊆ {z | u a - c ≤ l z} :=
      convexHull_min (fun z hz => show u a - c ≤ l z by linarith [hmin z hz,hl z])
        (convex_halfSpace_ge l.isLinear _)
    have ht : convexHull ℝ (F : Set D) ⊆ {z | l z ≤ u b - c} :=
      convexHull_min (fun z hz => show l z ≤ u b - c by linarith [hmax z hz,hl z])
        (convex_halfSpace_le l.isLinear _)
    constructor <;> linarith [hl x,show u a-c ≤ l x from hs hx,show l x ≤ u b-c from ht hx]
  obtain ⟨v,hv,eq,hv'⟩ := he.interval ho hn uu ib
  obtain ⟨r,hr'⟩ := A.proportional hf (A.V.sub_mem hu hv) (by
    intro x hx
    exact sub_eq_zero.mpr (eq x (subset_convexHull ℝ _ hx)).symm)
  have vh (x) (hx : x ∈ E) := hv' x (subset_convexHull ℝ _
    (extremePoints_convexHull_subset (mem_vertices.mp (A.inside hre hx))))
  have sl (x) (hx : x ∈ E) : 0 ≤ A.slack F E x := by
    by_cases h : x ∈ F
    · exact ((A.sl hf).2.1 x h).ge
    exact ((A.sl hf).2.2 x hx h).le
  rcases le_total 0 r with h | h
  · have h' : u i - v i = r * A.slack F E i := hr' i hi
    exact ⟨a,ha,.inl (by linarith [(vh i hi).1,mul_nonneg h (sl i hi)])⟩
  have h' : u j - v j = r * A.slack F E j := hr' j hj
  exact ⟨b,hb,.inr (by linarith [(vh j hj).2,mul_nonpos_of_nonpos_of_nonneg h (sl j hj)])⟩

/-- Well-founded induction over all nonempty faces, with the whole
polytope as root. No dimension formula or chosen facet chain is needed. -/
theorem exposed_induction (hs : S.Nonempty) (R : Set D → Prop)
    (step : ∀ F, IsExposed ℝ (convexHull ℝ (S : Set D)) F → F.Nonempty →
      (∀ G, IsExposed ℝ F G → G.Nonempty → G ⊂ F → R G) → R F) :
    R (convexHull ℝ (S : Set D)) := by
  suffices aux : ∀ T : Finset D, IsExposed ℝ (convexHull ℝ (S : Set D))
      (convexHull ℝ (T : Set D)) → (convexHull ℝ (T : Set D)).Nonempty →
      R (convexHull ℝ (T : Set D)) from
    aux S (.refl _) (convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hs))
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ht hn
    apply step _ ht hn
    intro G hg hg' hgt
    have hsub : T.filter (· ∈ G) ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩
      intro he
      have hh := exposed_hull hg
      rw [he] at hh
      exact hgt.2 hh.subset
    have h' := ih _ hsub
    rw [exposed_hull hg] at h'
    exact h' (exposed_trans ht hg) hg'

#print axioms Cloud.reached_iff_ex
#print axioms reached_exposed
#print axioms geometric_extension
#print axioms intrinsic_extension
#print axioms exposed_trans
#print axioms exposed_induction
#print axioms cover_iff_extendsEffects
end Winter
