import WinterFaces
import WinterChains
import Mathlib.Order.Preorder.Chain
import Mathlib.Data.Set.Finite.Lemmas

/-!
Flags of actual finite convex hulls. We count Mathlib maximal chains, including
their greatest element. Neither purity nor any incidence count is assumed.
-/
noncomputable section
open scoped Classical
open Set
namespace Winter
namespace Cloud

variable {L : Type*} (A : Cloud L) (S : Finset L)

/-- The inclusion order on nonempty exposed subconfigurations of S. -/
abbrev FaceOrder := {F : Finset L // A.Ex F S}

instance finite_faceOrder : Finite (A.FaceOrder S) :=
  Finite.of_injective (fun F : A.FaceOrder S =>
    (⟨F.val,Finset.mem_powerset.mpr F.property.1⟩ : ↥S.powerset))
    (fun _ _ h => Subtype.ext (congrArg (fun a : ↥S.powerset => a.val) h))

instance finite_flags : Finite (Flag (A.FaceOrder S)) :=
  Finite.of_injective (fun f : Flag (A.FaceOrder S) => (f : Set (A.FaceOrder S)))
    (fun _ _ h => Flag.ext h)

variable {A S} {F G : Finset L}

private theorem full_ex (A : Cloud L) (hs : S.Nonempty) : A.Ex S S :=
  ⟨Finset.Subset.refl _,hs,0,A.V.zero_mem,fun _ _ => rfl,fun _ h hn => (hn h).elim⟩

private theorem full_mem (c : Flag (A.FaceOrder S)) (hs : S.Nonempty) :
    (⟨S,full_ex A hs⟩ : A.FaceOrder S) ∈ c :=
  Flag.mem_iff_forall_le_or_ge.mpr fun G _ => Or.inr G.property.1

private theorem sub_ex (h : A.Ex G S) (hgf : G ⊆ F) (hfs : F ⊆ S) : A.Ex G F := by
  obtain ⟨_,hn,u,hu,hz,hp⟩ := h
  exact ⟨hgf,hn,u,hu,hz,fun i hi => hp i (hfs hi)⟩

private def liftFace (hf : A.MaxFace F S) (g : A.FaceOrder F) : A.FaceOrder S :=
  ⟨g.val,g.property.trans hf.1⟩

private theorem of_facet (hf : A.MaxFace F S) (g : A.FaceOrder S) (hg : F ⊆ g.val)
    (hn : g.val ≠ S) : g.val ⊆ F :=
  hf.2.2 _ g.property hg (Finset.ssubset_iff_subset_ne.mpr ⟨g.property.1,hn⟩)

/-- Add S to a maximal chain of a facet. The maximality check uses exactly
that there is no nonempty proper exposed subset strictly above F. -/
def pushFlag (hf : A.MaxFace F S) (c : Flag (A.FaceOrder F)) :
    Flag (A.FaceOrder S) where
  carrier := {g | g.val = S ∨ ∃ y ∈ c, liftFace hf y = g}
  Chain' := by
    rintro x (hx|⟨a,ha,rfl⟩) y (hy|⟨b,hb,rfl⟩) _
    · exact Or.inr (show y.val ⊆ x.val by rw [hx]; exact y.property.1)
    · exact Or.inr (show b.val ⊆ x.val by rw [hx]; exact (liftFace hf b).property.1)
    · exact Or.inl (show a.val ⊆ y.val by rw [hy]; exact (liftFace hf a).property.1)
    · exact c.le_or_le ha hb
  max_chain' := by
    intro T hT hsub
    refine Subset.antisymm hsub ?_
    intro g hg
    by_cases hn : g.val = S
    · exact Or.inl hn
    have hft : (⟨F,hf.1⟩ : A.FaceOrder S) ∈ T :=
      hsub (Or.inr ⟨_,full_mem c hf.1.2.1,rfl⟩)
    have hgf : g.val ⊆ F := (hT.total hg hft).elim id (fun k => of_facet hf g k hn)
    let u : A.FaceOrder F := ⟨g.val,sub_ex g.property hgf hf.1.1⟩
    refine Or.inr ⟨u,Flag.mem_iff_forall_le_or_ge.mpr ?_,rfl⟩
    intro y hy
    have hyt : liftFace hf y ∈ T := hsub (Or.inr ⟨y,hy,rfl⟩)
    exact hT.total hg hyt

private theorem push_mem (hf : A.MaxFace F S) (c : Flag (A.FaceOrder F)) :
    (⟨F,hf.1⟩ : A.FaceOrder S) ∈ pushFlag hf c :=
  Or.inr ⟨_,full_mem c hf.1.2.1,rfl⟩

private theorem lift_mem (hf : A.MaxFace F S) (c : Flag (A.FaceOrder F))
    (y : A.FaceOrder F) : liftFace hf y ∈ pushFlag hf c ↔ y ∈ c := by
  constructor
  · rintro (he|⟨z,hz,he⟩)
    · exact False.elim (hf.2.1.2 (show S ⊆ F by rw [← he]; exact y.property.1))
    · exact (show z = y from Subtype.ext (congrArg (fun a : A.FaceOrder S => a.val) he)) ▸ hz
  exact fun hy => Or.inr ⟨y,hy,rfl⟩

/-- Remove S from a maximal chain containing F. -/
def pullFlag (hf : A.MaxFace F S) (c : Flag (A.FaceOrder S))
    (hc : (⟨F,hf.1⟩ : A.FaceOrder S) ∈ c) : Flag (A.FaceOrder F) where
  carrier := {y | liftFace hf y ∈ c}
  Chain' := fun _ hx _ hy _ => c.le_or_le hx hy
  max_chain' := by
    intro T hT ht
    refine Subset.antisymm ht ?_
    intro x hx
    apply Flag.mem_iff_forall_le_or_ge.mpr
    intro g hg
    rcases c.le_or_le hg hc with hgf|hfg
    · let y : A.FaceOrder F := ⟨g.val,sub_ex g.property hgf hf.1.1⟩
      exact hT.total hx (show y ∈ T from ht (show liftFace hf y ∈ c from hg))
    exact Or.inl (Finset.Subset.trans x.property.1 hfg)

private theorem push_pull (hf : A.MaxFace F S) (c : Flag (A.FaceOrder S))
    (hc : (⟨F,hf.1⟩ : A.FaceOrder S) ∈ c) : pushFlag hf (pullFlag hf c hc) = c := by
  apply SetLike.ext
  intro x
  constructor
  · rintro (hx|⟨y,hy,rfl⟩)
    · have hn := x.property.2.1.mono x.property.1
      have he : x = ⟨S,full_ex A hn⟩ := Subtype.ext hx
      rw [he]
      exact full_mem c hn
    · exact hy
  intro hx
  by_cases hn : x.val = S
  · exact Or.inl hn
  have hxf : x.val ⊆ F := (c.le_or_le hx hc).elim id (fun k => of_facet hf x k hn)
  exact Or.inr ⟨⟨x.val,sub_ex x.property hxf hf.1.1⟩,hx,rfl⟩



/-- Every maximal chain above the point case contains a facet. Take a
proper member with the largest number of generators, then a facet above it. -/
theorem flag_facet (hr : A.Reached S) (hs : 1 < S.card)
    (c : Flag (A.FaceOrder S)) :
    ∃ F : ↥(A.facets S), (⟨F.val,(mem_facets.mp F.property).1⟩ : A.FaceOrder S) ∈ c := by
  let T : Set (A.FaceOrder S) := {g | g ∈ c ∧ g.val ≠ S}
  have hn : T.Nonempty := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hs)
    obtain ⟨u,hu,hz,hp⟩ := A.exposed i (A.inside hr hi)
    have hi' : A.Ex {i} S :=
      ⟨Finset.singleton_subset_iff.mpr hi,Finset.singleton_nonempty i,u,hu,
       fun j hj => (Finset.mem_singleton.mp hj).symm ▸ hz,
       fun j hj h => hp j (A.inside hr hj) (fun hj' => h (Finset.mem_singleton.mpr hj'))⟩
    by_contra h
    have hmem : (⟨{i},hi'⟩ : A.FaceOrder S) ∈ c := by
      apply Flag.mem_iff_forall_le_or_ge.mpr
      intro g hg
      have he : g.val = S := by_contra fun hn => h ⟨g,hg,hn⟩
      exact Or.inl (show ({i} : Finset L) ⊆ g.val by rw [he]; exact hi'.1)
    exact h ⟨_,hmem,fun h' => hs.not_ge (by rw [← h']; simp)⟩
  obtain ⟨g,⟨hg,hg'⟩,hm⟩ := T.exists_max_image (fun x => x.val.card) (toFinite T) hn
  obtain ⟨F,hF,hgF⟩ := A.over g.property
    (Finset.ssubset_iff_subset_ne.mpr ⟨g.property.1,hg'⟩)
  refine ⟨⟨F,mem_facets.mpr hF⟩,Flag.mem_iff_forall_le_or_ge.mpr ?_⟩
  intro k hk
  by_cases he : k.val = S
  · exact Or.inl (show F ⊆ k.val by rw [he]; exact hF.1.1)
  have hkg : k.val ⊆ g.val := by
    rcases c.le_or_le hk hg with h|h
    · exact h
    exact (Finset.eq_of_subset_of_card_le h (hm k ⟨hk,he⟩)).symm.subset
  exact Or.inr (Finset.Subset.trans hkg hgF)

/-- A flag determines the first proper face uniquely. No ordering of
the vertices or of the facets is used in this bijection. -/
def flagEquiv (hr : A.Reached S) (hs : 1 < S.card) :
    (Σ F : ↥(A.facets S), Flag (A.FaceOrder F.val)) ≃ Flag (A.FaceOrder S) :=
  Equiv.ofBijective (fun p => pushFlag (mem_facets.mp p.1.property) p.2) (by
    constructor
    · rintro ⟨f,c⟩ ⟨g,d⟩ he
      have hf := mem_facets.mp f.property
      have hg := mem_facets.mp g.property
      change pushFlag hf c = pushFlag hg d at he
      have hf' := push_mem hf c
      rw [he] at hf'
      have hfg : f = g := by
        apply Subtype.ext
        rcases (pushFlag hg d).le_or_le hf' (push_mem hg d) with h|h
        · exact Finset.Subset.antisymm h (hf.2.2 _ hg.1 h hg.2.1)
        · exact Finset.Subset.antisymm (hg.2.2 _ hf.1 h hf.2.1) h
      subst g
      have hcd : c = d := by
        apply SetLike.ext
        intro y
        rw [← lift_mem hf c,← lift_mem hf d,he]
      subst d
      rfl
    · intro c
      obtain ⟨f,hf⟩ := flag_facet hr hs c
      exact ⟨⟨f,pullFlag (mem_facets.mp f.property) c hf⟩,push_pull (mem_facets.mp f.property) c hf⟩)

private theorem singleton_flags (A : Cloud L) (hs : S.card ≤ 1) :
    Nat.card (Flag (A.FaceOrder S)) = 1 := by
  have he (g : A.FaceOrder S) : g.val = S :=
    Finset.eq_of_subset_of_card_le g.property.1
      (hs.trans (Finset.card_pos.mpr g.property.2.1))
  have hl (g k : A.FaceOrder S) : g ≤ k :=
    (show g.val ⊆ k.val by rw [he g,he k])
  have hmem (c : Flag (A.FaceOrder S)) (g : A.FaceOrder S) : g ∈ c :=
    Flag.mem_iff_forall_le_or_ge.mpr fun k _ => Or.inl (hl g k)
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨⟨fun c d => SetLike.ext fun g => iff_of_true (hmem c g) (hmem d g)⟩,
    ⟨⟨Set.univ,fun x _ y _ _ => Or.inl (hl x y),
      fun _ _ h => Subset.antisymm h (subset_univ _)⟩⟩⟩

theorem flags_card {S : Finset L} (hr : A.Reached S) :
    A.flags S = Nat.card (Flag (A.FaceOrder S)) := by
  by_cases hs : S.card ≤ 1
  · rw [flags,if_pos hs,singleton_flags A hs]
  have hp := lt_of_not_ge hs
  rw [flags,if_neg hs,← Nat.card_congr (flagEquiv hr hp),Nat.card_sigma]
  exact Finset.sum_congr rfl (fun F _ => flags_card (S := F.val) (.step hr (mem_facets.mp F.property)))
termination_by S.card
decreasing_by exact Finset.card_lt_card (mem_facets.mp F.property).2.1

end Cloud



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The entire order of nonempty exposed faces of the given set.
The ambient set is included when nonempty. -/
abbrev ExposedFace (P : Set E) := {F : Set E // F.Nonempty ∧ IsExposed ℝ P F}

private theorem extreme_mem {S T : Finset E} (ht : T ⊆ vertices S)
    {x : E} (hx : x ∈ vertices S) (h : x ∈ convexHull ℝ (T : Set E)) : x ∈ T := by
  have hs : convexHull ℝ (T : Set E) ⊆ convexHull ℝ (S : Set E) := by
    rw [← vertices_hull S]
    exact convexHull_mono (Finset.coe_subset.mpr ht)
  exact extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset hs ⟨h,mem_vertices.mp hx⟩)

variable [FiniteDimensional ℝ E]

/-- The maximizing generator sets form the same order as the actual faces.
This works for redundant finite presentations of the input hull. -/
def faceOrderIso (S : Finset E) :
    (polytope S).FaceOrder (polytope S).P ≃o ExposedFace (convexHull ℝ (S : Set E)) where
  toFun F :=
    ⟨convexHull ℝ (F.val : Set E), (Finset.coe_nonempty.mpr F.property.2.1).convexHull,
      by rw [← vertices_hull S]; exact exposed_of_cloud_ex F.property⟩
  invFun G := ⟨(vertices S).filter (· ∈ G.val),by
    apply cloud_ex_of_exposed S _ G.property.1
    rw [vertices_hull]
    exact G.property.2⟩
  left_inv F := by
    apply Subtype.ext
    ext x
    change x ∈ (vertices S).filter (· ∈ convexHull ℝ (F.val : Set E)) ↔ x ∈ F.val
    rw [Finset.mem_filter]
    exact ⟨fun h => extreme_mem F.property.1 h.1 h.2,
      fun hx => ⟨F.property.1 hx,subset_convexHull ℝ _ hx⟩⟩
  right_inv G := Subtype.ext (reached_exposed G.property.2 G.property.1).2
  map_rel_iff' := by
    intro F G
    change convexHull ℝ (F.val : Set E) ⊆ convexHull ℝ (G.val : Set E) ↔ F.val ⊆ G.val
    exact ⟨fun h x hx => extreme_mem G.property.1 (F.property.1 hx) (h (subset_convexHull ℝ _ hx)),
      fun h => convexHull_mono (Finset.coe_subset.mpr h)⟩

theorem finite_geometric_flags (S : Finset E) :
    Finite (Flag (ExposedFace (convexHull ℝ (S : Set E)))) :=
  Finite.of_equiv _ (Flag.map (faceOrderIso S))

/-- The recursive integer used by the volume bound counts precisely the
Mathlib maximal chains of actual nonempty exposed faces. -/
theorem flags_eq_card (S : Finset E) (_hs : S.Nonempty) :
    (polytope S).flags (polytope S).P =
      Nat.card (Flag (ExposedFace (convexHull ℝ (S : Set E)))) := by
  exact (Cloud.flags_card (A := polytope S) .root).trans (Nat.card_congr (Flag.map (faceOrderIso S)))

#print axioms Cloud.flagEquiv
#print axioms Cloud.flags_card
#print axioms faceOrderIso
#print axioms flags_eq_card
end Winter


