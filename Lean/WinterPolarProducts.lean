import WinterPolarBridge
import Mathlib.Analysis.Convex.Combination

/-!
Finding two independent edge directions inside a genuine product of finite
polytopes. A vertex has an incident exposed edge by descent through faces.
No graph-connectivity axiom or simplicity assumption is needed.
-/
noncomputable section
open Set Module Winter AffineExtension
open scoped Classical

namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {T : Finset L} {p q r : L}

private theorem other_larger (hr : A.Reached T) (h : A.MaxFace {p} T)
    (hq : q ∈ T) (hq' : q ≠ p) (hr' : r ∈ T) (hrq : r ≠ q) :
    A.slack {p} T r < A.slack {p} T q := by
  obtain ⟨u,hu,h0,hp⟩ := A.exposed q (A.inside hr hq)
  have hm := A.V.sub_mem hu (A.V.smul_mem (u p) A.unit)
  obtain ⟨c,hc⟩ := A.proportional h hm (by simp)
  have he : -u p = c*A.slack {p} T q := by simpa [h0] using hc q hq
  have he' : u r-u p = c*A.slack {p} T r := by simpa using hc r hr'
  have hneg : c < 0 := by
    by_contra! hn
    have hsq := (A.sl h).2.2 q hq (by simpa using hq')
    have hu' := hp p (A.inside hr (h.1.1 (Finset.mem_singleton_self _))) hq'.symm
    linarith [mul_nonneg hn hsq.le]
  by_contra! hle
  linarith [hp r (A.inside hr hr') hrq,mul_le_mul_of_nonpos_left hle hneg.le]

theorem incident_edge {T : Finset L} (hr : A.Reached T) (hp : p ∈ T)
    (hn : ∃ q ∈ T, q ≠ p) :
    ∃ q ∈ T, q ≠ p ∧ A.Ex {p,q} T := by
  obtain ⟨u,hu,uz,up⟩ := A.exposed p (A.inside hr hp)
  have he : A.Ex {p} T := by
    refine ⟨Finset.singleton_subset_iff.mpr hp,Finset.singleton_nonempty _,u,hu,?_,?_⟩
    · simpa using uz
    · exact fun x hx hn' => up x (A.inside hr hx) (by simpa using hn')
  obtain ⟨q,hq,hq'⟩ := hn
  obtain ⟨F,hf,hs⟩ := A.over he ⟨he.1,fun h => hq' (Finset.mem_singleton.mp (h hq))⟩
  by_cases h : ∃ r ∈ F, r ≠ p
  · obtain ⟨r,hR,hrp,hE⟩ := incident_edge (T:=F)
      (.step hr hf) (hs (Finset.mem_singleton_self p)) h
    exact ⟨r,hf.1.1 hR,hrp,hE.trans hf.1⟩
  have he' : F = {p} := Finset.Subset.antisymm
    (fun r hR => Finset.mem_singleton.mpr (by by_contra hn; exact h ⟨r,hR,hn⟩)) hs
  subst F
  have hsub : ({p,q} : Finset L) ⊆ T := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with he|he
    · exact he.symm ▸ hp
    · exact he.symm ▸ hq
  refine ⟨q,hq,hq',hsub,⟨p,Finset.mem_insert_self _ _⟩,0,A.V.zero_mem,fun _ _ => rfl,?_⟩
  intro r hr' hn'
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn'
  exact (lt_asymm (other_larger hr hf hq hq' hr' hn'.2)
    (other_larger hr hf hr' hn'.1 hq (Ne.symm hn'.2))).elim
termination_by T.card
decreasing_by exact Finset.card_lt_card hf.2.1
end Winter.Cloud

namespace WinterPolar

variable {D E X Y : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem vertex_edge {S : Finset D} {p : D}
    (hp : p ∈ (convexHull ℝ (S : Set D)).extremePoints ℝ)
    (hs : (convexHull ℝ (S : Set D)).Nontrivial) :
    ∃ q : D, q ≠ p ∧ IsExposed ℝ (convexHull ℝ (S : Set D)) (convexHull ℝ ({p,q} : Set D)) := by
  have hn : ∃ q ∈ vertices S, q ≠ p := by
    by_contra h
    have hsub : (vertices S : Set D) ⊆ {p} :=
      fun q hq => mem_singleton_iff.mpr (by by_contra hn; exact h ⟨q,hq,hn⟩)
    have he := convexHull_mono (𝕜 := ℝ) hsub
    rw [vertices_hull,convexHull_singleton] at he
    obtain ⟨x,hx,hx'⟩ := hs.exists_ne p
    exact hx' (he hx)
  obtain ⟨q,_,hq,hE⟩ := Cloud.incident_edge (A:=polytope S)
    (T:=vertices S) .root (mem_vertices.mpr hp) hn
  have he := exposed_of_cloud_ex hE
  change IsExposed ℝ (convexHull ℝ (vertices S : Set D)) _ at he
  rw [vertices_hull] at he
  exact ⟨q,hq,by simpa using he⟩

omit [FiniteDimensional ℝ X] in
theorem exposed_equiv (e : X ≃ₗ[ℝ] Y) {A C : Set X} (h : IsExposed ℝ A C) :
    IsExposed ℝ (e '' A) (e '' C) := by
  intro hn
  obtain ⟨_,i,hi,_⟩ := hn
  obtain ⟨u,hu⟩ := h ⟨i,hi⟩
  refine ⟨u.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap,?_⟩
  rw [hu]
  ext y
  constructor
  · rintro ⟨x,⟨hx,hm⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    change u (e.symm (e z)) ≤ u (e.symm (e x))
    simpa using hm z hz
  · rintro ⟨⟨x,hx,rfl⟩,he⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    intro z hz
    have hm : u (e.symm (e z)) ≤ u (e.symm (e x)) := he _ ⟨z,hz,rfl⟩
    simpa using hm

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem exposed_prod {A C : Set X} {B D : Set Y} (ha : IsExposed ℝ A C)
    (hb : IsExposed ℝ B D) : IsExposed ℝ (A ×ˢ B) (C ×ˢ D) := by
  rintro ⟨⟨a,b⟩,ha',hb'⟩
  obtain ⟨u,hu⟩ := ha ⟨a,ha'⟩
  obtain ⟨v,hv⟩ := hb ⟨b,hb'⟩
  refine ⟨u.coprod v,?_⟩
  rw [hu,hv]
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    exact ⟨⟨hx,hy⟩,fun _ hz => add_le_add (hx' _ hz.1) (hy' _ hz.2)⟩
  · rintro ⟨⟨hx,hy⟩,he⟩
    refine ⟨⟨hx,fun i hi => ?_⟩,hy,fun j hj => ?_⟩
    · have hh : u i + v y ≤ u x + v y := he (i,y) ⟨hi,hy⟩
      exact le_of_add_le_add_right hh
    · have hh : u x + v j ≤ u x + v y := he (x,j) ⟨hx,hj⟩
      exact le_of_add_le_add_left hh

def axes (a : X) (b : Y) : Bool → X × Y
  | false => (a,0)
  | true => (0,b)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private theorem axes_indep {a : X} {b : Y} (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearIndependent ℝ (axes a b) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  simp only [Fintype.sum_bool,axes] at hg
  cases i
  · have he := congrArg Prod.fst hg
    simpa [smul_eq_zero,ha] using he
  · have he := congrArg Prod.snd hg
    simpa [smul_eq_zero,hb] using he


omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ E] in
private theorem pair_image (e : (X × Y) ≃ₗ[ℝ] (ℝ × E)) (x y : X) (a b : Y)
    (hp : e (x,a) = (1,0)) :
    e '' (convexHull ℝ ({x,y} : Set X) ×ˢ convexHull ℝ ({a,b} : Set Y)) =
    square (e ∘ axes (y-x) (b-a)) := by
  rw [← convexHull_prod]
  change e.toLinearMap '' convexHull ℝ _ = _
  rw [LinearMap.image_convexHull]
  apply congrArg (convexHull ℝ)
  have he₁ : (1,0) + e (y-x,0) = e (y,a) := by
    rw [← hp,← map_add]
    simp
  have he₂ : (1,0) + e (0,b-a) = e (x,b) := by
    rw [← hp,← map_add]
    simp
  have he₃ : e (y,a) + e (0,b-a) = e (y,b) := by
    rw [← map_add]
    simp
  have hprod : ({x,y} : Set X) ×ˢ ({a,b} : Set Y) =
      {(x,a),(y,a),(x,b),(y,b)} := by
    ext ⟨i,j⟩
    simp only [mem_prod,mem_insert_iff,mem_singleton_iff,Prod.mk.injEq]
    tauto
  rw [hprod]
  simp only [image_insert_eq,image_singleton,corners,Function.comp_apply,axes,
    LinearEquiv.coe_coe,hp,he₃,he₁,he₂]

private theorem proper_square {A : Set (ℝ × E)} {d : Bool → ℝ × E}
    (h : 2 < finrank ℝ (vectorSpan ℝ A)) (hd : LinearIndependent ℝ d) :
    ∃ x ∈ A, x ∉ square d := by
  by_contra! hs
  have hl : vectorSpan ℝ A ≤ Submodule.span ℝ (range d) := by
    apply le_trans (vectorSpan_mono ℝ (show A ⊆ square d from hs))
    rw [square,← direction_affineSpan,affineSpan_convexHull,direction_affineSpan]
    have hn : (1,0) ∈ corners (1,0) (d false) (d true) := by simp [corners]
    rw [vectorSpan_eq_span_vsub_set_right ℝ hn,Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    have he (i : Bool) : d i ∈ Submodule.span ℝ (range d) :=
      Submodule.subset_span (mem_range_self i)
    simp only [corners,mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with hx|hx|hx|hx <;> rw [hx] <;>
      simp only [vsub_eq_sub,add_assoc,add_sub_cancel_left,sub_self,SetLike.mem_coe]
    · exact Submodule.zero_mem _
    · exact he false
    · exact he true
    · exact Submodule.add_mem _ (he false) (he true)
  have hh := Submodule.finrank_mono hl
  rw [finrank_span_eq_card hd,Fintype.card_bool] at hh
  exact h.not_ge hh

/-- A product of dimension at least three has a proper parallelogram face
at the specified exposed vertex. The factors can be any finite polytopes. -/
theorem product_square
    (e : (X × Y) ≃ₗ[ℝ] (ℝ × E)) {S : Finset X} {T : Finset Y}
    (ns : (convexHull ℝ (S : Set X)).Nontrivial)
    (nt : (convexHull ℝ (T : Set Y)).Nontrivial)
    {A : Set (ℝ × E)}
    (ha : e '' (convexHull ℝ (S : Set X) ×ˢ convexHull ℝ (T : Set Y)) = A)
    (hd : 2 < finrank ℝ (vectorSpan ℝ A))
    (hv : IsExposed ℝ A {(1,0)}) :
    ∃ d : Bool → ℝ × E, IsExposed ℝ A (square d) ∧
      (∃ x ∈ A, x ∉ square d) ∧ LinearIndependent ℝ d := by
  have h := exposed_equiv e.symm hv
  rw [← ha,image_singleton,← image_comp,show (e.symm ∘ e) = id from
    funext e.symm_apply_apply,image_id] at h
  obtain ⟨x,a,hp⟩ : ∃ x a, e.symm (1,0) = (x,a) :=
    ⟨(e.symm (1,0)).1,(e.symm (1,0)).2,rfl⟩
  rw [hp] at h
  have hh := h.isExtreme.mem_extremePoints
  rw [extremePoints_prod] at hh
  obtain ⟨y,hy,hy'⟩ := vertex_edge hh.1 ns
  obtain ⟨b,hb,hb'⟩ := vertex_edge hh.2 nt
  have he := exposed_equiv e (exposed_prod hy' hb')
  have hp' : e (x,a) = (1,0) := by rw [← hp,e.apply_symm_apply]
  rw [ha,pair_image e x y a b hp'] at he
  have hi : LinearIndependent ℝ (e ∘ axes (y-x) (b-a)) :=
    (axes_indep (sub_ne_zero.mpr hy) (sub_ne_zero.mpr hb)).map' e.toLinearMap e.ker
  exact ⟨_,he,proper_square hd hi,hi⟩

/-- Explicit presentation of a symmetric dual block as a product, with
the common height vertex exposed. At least one product factor must have
dimension greater than one. -/
structure ProductBlock (A : Set (ℝ × E)) (e : (X × Y) ≃ₗ[ℝ] (ℝ × E))
    (S : Finset X) (T : Finset Y) : Prop where
  first : (convexHull ℝ (S : Set X)).Nontrivial
  second : (convexHull ℝ (T : Set Y)).Nontrivial
  decomposition : e '' (convexHull ℝ (S : Set X) ×ˢ convexHull ℝ (T : Set Y)) = A
  rank : 2 < finrank ℝ (vectorSpan ℝ A)
  vertex : IsExposed ℝ A {(1,0)}
  symmetric : ∀ x ∈ A, -x ∈ A

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem ProductBlock.finite {A : Set (ℝ × E)} {e : (X × Y) ≃ₗ[ℝ] (ℝ × E)}
    {S : Finset X} {T : Finset Y} (ha : ProductBlock A e S T) :
    ∃ H : Finset (ℝ × E), A = convexHull ℝ (H : Set (ℝ × E)) := by
  refine ⟨(S ×ˢ T).image e,?_⟩
  rw [← ha.decomposition,← convexHull_prod,Finset.coe_image,Finset.coe_product]
  exact e.toLinearMap.image_convexHull _

variable {F Z W : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The case of two free sums on the primal side, expressed by the
corresponding product decompositions on their dual blocks. -/
theorem two_product_polars
    {A : Set (ℝ × E)} {e : (X × Y) ≃ₗ[ℝ] (ℝ × E)} {S : Finset X} {T : Finset Y}
    {B : Set (ℝ × F)} {g : (Z × W) ≃ₗ[ℝ] (ℝ × F)} {U : Finset Z} {V : Finset W}
    (ha : ProductBlock A e S T) (hb : ProductBlock B g U V) :
    ¬ExtendsEffects (polarPair (WinterSlices.sync (primal A) (primal B))) := by
  obtain ⟨d,hd,hp,hi⟩ := product_square e ha.first ha.second ha.decomposition ha.rank ha.vertex
  obtain ⟨d',hd',hp',hi'⟩ := product_square g hb.first hb.second hb.decomposition hb.rank hb.vertex
  obtain ⟨_,hs⟩ := ha.finite
  obtain ⟨_,ht⟩ := hb.finite
  exact polar_sync_no_extension hs ht ha.symmetric hb.symmetric hd hd' hp hp' hi hi'

#print axioms vertex_edge
#print axioms product_square
#print axioms two_product_polars
end WinterPolar
