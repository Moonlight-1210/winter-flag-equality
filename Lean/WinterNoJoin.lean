import WinterWidthDrop

/-!
A join of positive ambient horizontal dimension cannot have two full,
parallel, disjoint layers. This is proved by splitting affine functions,
without invoking a combinatorial description of facets of a join.
-/

noncomputable section
open scoped Classical
open Set Module Winter
namespace WinterSlices

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K Y Z : Set (ℝ × E)} {T : Set (ℝ × F)}

local instance (priority := high) : DecidableEq (ℝ × E) := fun a b => Classical.propDecidable (a=b)
local notation "body" R => convexHull ℝ (R : Set (ℝ × E))

/-- An affine function vanishing on a spanning layer cannot depend on
horizontal variables anywhere, even away from the body. -/
theorem horizontal_constant {t : ℝ} {U : Set E} (hn : U.Nonempty)
    (hs : vectorSpan ℝ U = ⊤)
    {f : ℝ × E → ℝ} (hf : f ∈ affineSpace (ℝ × E))
    (hz : ∀ x ∈ U, f (t,x) = 0) :
    ∀ s x y, f (s,x) = f (s,y) := by
  obtain ⟨l,c,hl⟩ := hf
  let g := l.comp (LinearMap.inr ℝ ℝ E)
  obtain ⟨a,ha⟩ := hn
  have he (s : ℝ) (x : E) : f (s,x) = l (s,0) + g x + c := by
    rw [hl]
    change _ = l (s,0) + l (0,x) + c
    rw [← map_add]
    simp
  have hk : vectorSpan ℝ U ≤ g.ker := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ ha,Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    change g (x-a) = 0
    rw [map_sub]
    linarith [he t x,he t a,hz x hx,hz a ha]
  rw [hs] at hk
  have h0 (x) : g x = 0 := hk Submodule.mem_top
  intro s x y
  rw [he,he s y,h0 x,h0 y]

private theorem top_side {R : Finset (ℝ × E)} (hk : Layered (body R))
    (hU : vectorSpan ℝ (cut (body R) 0) = ⊤)
    (he : (body R) = convexHull ℝ (Y ∪ Z)) (hj : JoinSplit Y Z) :
    (∀ p ∈ vertices R, p.1 = 1 → p ∈ Y) ∨
    (∀ p ∈ vertices R, p.1 = 1 → p ∈ Z) := by
  have hv (p) (hp : p ∈ vertices R) : p ∈ Y ∪ Z :=
    extremePoints_convexHull_subset (he ▸ mem_vertices.mp hp)
  have h : (Prod.fst : ℝ × E → ℝ) ∈ affineSpace (ℝ × E) :=
    ⟨LinearMap.fst ℝ ℝ E,0,by simp⟩
  obtain ⟨f,hf,hy,hz⟩ := hj _ h
  have hb : ∀ p ∈ bottom (vertices R), f p = (0 : ℝ × E → ℝ) p := by
    intro p hp
    obtain ⟨hp,hp0⟩ := Finset.mem_filter.mp hp
    exact (hv _ hp).elim (fun h => (hy p h).trans hp0) (hz p)
  have hh := affine_agree_hull hf (affineSpace (ℝ × E)).zero_mem hb
  rw [hk.bottom_hull] at hh
  have hc := horizontal_constant hk.both.1 hU hf (t:=0) (fun x hx => hh (0,x) ⟨rfl,hx⟩)
  by_cases h : ∀ p ∈ vertices R, p.1 = 1 → p ∈ Y
  · exact Or.inl h
  push Not at h
  obtain ⟨⟨t,x⟩,hx,ht,hn⟩ := h
  change t = 1 at ht
  subst t
  have hfx := hz _ ((hv _ hx).resolve_left hn)
  right
  rintro ⟨s,y⟩ hp hs
  change s = 1 at hs
  subst s
  exact (hv _ hp).resolve_left (fun he => zero_ne_one
    (hfx.symm.trans ((hc 1 x y).trans (hy _ he))))

private theorem not_one_side [Nontrivial E] {R : Finset (ℝ × E)}
    (hk : Layered (body R)) (hU : vectorSpan ℝ (cut (body R) 0) = ⊤)
    (hA : vectorSpan ℝ (cut (body R) 1) = ⊤)
    (he : (body R) = convexHull ℝ (Y ∪ Z)) (hj : JoinSplit Y Z)
    (hn : Z.Nonempty) (hy : ∀ p ∈ vertices R, p.1 = 1 → p ∈ Y) : False := by
  have hv (p) (hp : p ∈ vertices R) : p ∈ Y ∪ Z :=
    extremePoints_convexHull_subset (he ▸ mem_vertices.mp hp)
  have hor {f : ℝ × E → ℝ} (hf : f ∈ affineSpace (ℝ × E))
      (hz : ∀ p ∈ Y, f p = 0) : ∀ t x y, f (t,x) = f (t,y) := by
    have hb : ∀ p ∈ vertices R \ bottom (vertices R), f p = (0 : ℝ × E → ℝ) p := by
      intro p hp
      obtain ⟨hp,hp'⟩ := Finset.mem_sdiff.mp hp
      exact hz p (hy p hp ((hk.heights _ hp).resolve_left
        (fun h0 => hp' (Finset.mem_filter.mpr ⟨hp,h0⟩))))
    have hh := affine_agree_hull hf (affineSpace (ℝ × E)).zero_mem hb
    rw [hk.top_hull] at hh
    exact horizontal_constant hk.both.2 hA hf (t:=1) (fun x hx => hh (1,x) ⟨rfl,hx⟩)
  obtain ⟨v,hv',hvZ,hvY⟩ := hj.symm _ (show (1 : ℝ × E → ℝ) ∈ affineSpace (ℝ × E)
    from ⟨0,1,by simp⟩)
  have hb : ∀ p ∈ bottom (vertices R), p ∈ Z := by
    rintro ⟨t,x⟩ hp
    obtain ⟨hp,ht⟩ := Finset.mem_filter.mp hp
    change t = 0 at ht
    subst t
    refine (hv _ hp).resolve_left ?_
    intro hY
    have hz : ∀ p ∈ vertices R, v p = (0 : ℝ × E → ℝ) p := by
      rintro ⟨s,y⟩ hp
      rcases hk.heights _ hp with hs|hs
      · change s = 0 at hs
        subst s
        exact (hor hv' hvY 0 y x).trans (hvY _ hY)
      exact hvY _ (hy _ hp hs)
    have hh := affine_agree_hull hv' (affineSpace (ℝ × E)).zero_mem hz
    rw [vertices_hull,he] at hh
    obtain ⟨z,hz⟩ := hn
    exact one_ne_zero ((hvZ z hz).symm.trans
      (hh z (subset_convexHull ℝ _ (Or.inr hz))))
  obtain ⟨e,he'⟩ := exists_ne (0:E)
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℝ he'
  let w (p : ℝ × E) := g p.2
  have hw : w ∈ affineSpace (ℝ × E) :=
    ⟨g.comp (LinearMap.snd ℝ ℝ E),0,by simp [w]⟩
  obtain ⟨f,hf,hfZ,hfY⟩ := hj.symm _ hw
  have hfw := (affineSpace (ℝ × E)).sub_mem hf hw
  have hh := affine_agree_hull hfw (affineSpace (ℝ × E)).zero_mem
    (fun p hp => sub_eq_zero.mpr (hfZ p (hb p hp)))
  rw [hk.bottom_hull] at hh
  have hh' := horizontal_constant hk.both.1 hU hfw (t:=0) (fun x hx => hh (0,x) ⟨rfl,hx⟩)
  have heq : f (0,e)-g e = f (0,0)-g 0 := hh' 0 e 0
  rw [hg,map_zero,hor hf hfY 0 e 0] at heq
  linarith

theorem no_join_layers [Nontrivial E] (hk : Layered K) (hK : FiniteHull K)
    (hU : vectorSpan ℝ (cut K 0) = ⊤) (hA : vectorSpan ℝ (cut K 1) = ⊤) :
    ¬ JoinShape K := by
  obtain ⟨R,rfl⟩ := hK
  rintro ⟨Y,Z,hY,hZ,hj,he⟩
  rcases top_side hk hU he hj with h|h
  · exact not_one_side hk hU hA he hj hZ.nonempty h
  rw [union_comm] at he
  exact not_one_side hk hU hA he hj.symm hY.nonempty h

#print axioms no_join_layers
end WinterSlices
