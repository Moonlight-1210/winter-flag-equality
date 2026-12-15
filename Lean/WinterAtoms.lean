import WinterJoinStep

/-!
The canonical finest join partition of a finite configuration. A subset
is admissible if restricting the values to it and setting the rest to
zero preserves affine realizability on the entire configuration.
-/
noncomputable section
open scoped Classical
open AffineExtension
universe u
namespace Winter.Cloud
variable {L : Type u} {A : Cloud L} {B C D F : Finset L}

/-- The projection condition, allowing the empty and entire subsets. -/
def Cut (A : Cloud L) (C F : Finset L) : Prop :=
  ∀ u ∈ A.V, ∃ v ∈ A.V, ∀ z ∈ F, v z = if z ∈ C then u z else 0

theorem Cut.refl (A : Cloud L) (F : Finset L) : A.Cut F F :=
  fun u hu => ⟨u,hu,fun _ hz => (if_pos hz).symm⟩

theorem Cut.compl (h : A.Cut C F) : A.Cut (F \ C) F := by
  intro u hu
  obtain ⟨v,hv,he⟩ := h u hu
  refine ⟨u-v,A.V.sub_mem hu hv,fun z hz => ?_⟩
  by_cases hc : z ∈ C <;> simp [he _ hz,hz,hc]

theorem Cut.trans (h : A.Cut D C) (h' : A.Cut C F) (hd : D ⊆ C) : A.Cut D F := by
  intro u hu
  obtain ⟨v,hv,he⟩ := h u hu
  obtain ⟨w,hw,he'⟩ := h' v hv
  refine ⟨w,hw,fun z hz => ?_⟩
  rw [he' z hz]
  by_cases hc : z ∈ C
  · rw [if_pos hc,he _ hc]
  rw [if_neg hc,if_neg (mt (@hd z) hc)]

theorem Cut.restrict (h : A.Cut C F) (hd : D ⊆ F) : A.Cut (C ∩ D) D := by
  intro u hu
  obtain ⟨v,hv,he⟩ := h u hu
  exact ⟨v,hv,fun z hz => by simp [he z (hd hz),hz]⟩

/-- An atom has no further nontrivial join decomposition. -/
structure Atom (A : Cloud L) (C F : Finset L) : Prop where
  sub : C ⊆ F
  nonempty : C.Nonempty
  cut : A.Cut C F
  irreducible : ∀ D, ¬ A.Detaches D C

theorem exists_atom (A : Cloud L) {x : L} (hx : x ∈ F) :
    ∃ C, A.Atom C F ∧ x ∈ C := by
  let S := F.powerset.filter (fun C => x ∈ C ∧ A.Cut C F)
  have mem (C : Finset L) : C ∈ S ↔ C ⊆ F ∧ x ∈ C ∧ A.Cut C F := by
    simp [S]
  obtain ⟨C,hC,hmin⟩ := S.exists_min_image Finset.card
    ⟨F,(mem F).mpr ⟨Finset.Subset.refl F,hx,Cut.refl A F⟩⟩
  obtain ⟨hc,hxc,hcut⟩ := (mem C).mp hC
  have absurd_cut {D : Finset L} (hd : D ⊂ C) (hxd : x ∈ D) (hm : A.Cut D C) : False :=
    (Finset.card_lt_card hd).not_ge (hmin D ((mem D).mpr
      ⟨hd.1.trans hc,hxd,hm.trans hcut hd.1⟩))
  refine ⟨C,⟨hc,⟨x,hxc⟩,hcut,?_⟩,hxc⟩
  intro D h
  have hd : A.Cut D C := h.2.2
  by_cases hxd : x ∈ D
  · exact absurd_cut h.2.1 hxd hd
  obtain ⟨y,hy⟩ := h.1
  have hs : C \ D ⊂ C := ⟨Finset.sdiff_subset,fun he =>
    (Finset.mem_sdiff.mp (he (h.2.1.1 hy))).2 hy⟩
  exact absurd_cut hs (Finset.mem_sdiff.mpr ⟨hxc,hxd⟩) hd.compl

/-- Every admissible set is a union of atoms. -/
theorem Atom.subset_of_mem (hc : A.Atom C F) (hd : A.Cut D F)
    {x : L} (hxc : x ∈ C) (hxd : x ∈ D) : C ⊆ D := by
  by_contra hn
  have hs : D ∩ C ⊂ C :=
    ⟨Finset.inter_subset_right,fun he => hn (he.trans Finset.inter_subset_left)⟩
  exact hc.irreducible (D ∩ C)
    ⟨⟨x,Finset.mem_inter.mpr ⟨hxd,hxc⟩⟩,hs,hd.restrict hc.sub⟩

theorem Atom.eq_of_mem (hc : A.Atom C F) (hd : A.Atom D F)
    {x : L} (hxc : x ∈ C) (hxd : x ∈ D) : C = D :=
  Finset.Subset.antisymm (hc.subset_of_mem hd.cut hxc hxd) (hd.subset_of_mem hc.cut hxd hxc)

abbrev AtomIndex (A : Cloud L) (F : Finset L) := {C : Finset L // A.Atom C F}

instance finite_atomIndex (A : Cloud L) (F : Finset L) : Finite (A.AtomIndex F) :=
  Finite.of_injective (fun C : A.AtomIndex F =>
    (⟨C.val,Finset.mem_powerset.mpr C.property.sub⟩ : ↥F.powerset))
    (fun _ _ h => Subtype.ext (congrArg (fun a : ↥F.powerset => a.val) h))

private local instance (priority := high) atomDecidableEq (A : Cloud L) (F : Finset L) :
    DecidableEq (A.AtomIndex F) := fun _ _ => Classical.propDecidable _

/-- A partition by all atoms, unique up to names and values off F. -/
theorem atom_partition (A : Cloud L) (hn : F.Nonempty) :
    ∃ P : A.Partition F (A.AtomIndex F),
      ∀ i, F.filter (fun x => P.part x = i) = i.val := by
  have hcover (x : L) : ∃ C : A.AtomIndex F, x ∈ F → x ∈ C.val := by
    by_cases hx : x ∈ F
    · obtain ⟨C,hC,hxC⟩ := A.exists_atom hx
      exact ⟨⟨C,hC⟩,fun _ => hxC⟩
    obtain ⟨y,hy⟩ := hn
    obtain ⟨C,hC,_⟩ := A.exists_atom hy
    exact ⟨⟨C,hC⟩,fun h => (hx h).elim⟩
  choose f hf using hcover
  have eq_iff (i : A.AtomIndex F) (x : L) (hx : x ∈ F) : f x = i ↔ x ∈ i.val := by
    refine ⟨fun he => he ▸ hf x hx,fun hi => ?_⟩
    exact Subtype.ext ((f x).property.eq_of_mem i.property (hf x hx) hi)
  have onto (i : A.AtomIndex F) : ∃ x ∈ F, f x = i := by
    obtain ⟨x,hx⟩ := i.property.nonempty
    exact ⟨x,i.property.sub hx,(eq_iff i x (i.property.sub hx)).mpr hx⟩
  have closed (i : A.AtomIndex F) (v : A.Space F) :
      (fun z : F => if f z.val = i then v.val z else 0) ∈ A.Space F := by
    obtain ⟨u,hu,rfl⟩ := has_rep v
    obtain ⟨w,hw,he⟩ := i.property.cut u hu
    refine ⟨⟨w,hw⟩,?_⟩
    funext z
    change w z = if f z.val = i then u z else 0
    simp only [eq_iff i z z.property,he z z.property]
  refine ⟨⟨f,onto,closed⟩,?_⟩
  intro i
  ext x
  rw [Finset.mem_filter]
  exact ⟨fun h => (eq_iff i x h.1).mp h.2,
    fun h => ⟨i.property.sub h,(eq_iff i x (i.property.sub h)).mpr h⟩⟩

theorem Detaches.partition (h : A.Detaches B F) :
    ∃ I : Type u, ∃ _ : Fintype I, ∃ a b : I, a ≠ b ∧
      ∃ P : A.Partition F I, ∀ i C, ¬ A.Detaches C (F.filter (fun x => P.part x = i)) := by
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨y,hy⟩ := Finset.sdiff_nonempty.mpr h.2.1.2
  obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨C,hC,hxC⟩ := A.exists_atom (h.2.1.1 hx)
  obtain ⟨D,hD,hyD⟩ := A.exists_atom hy
  obtain ⟨P,hP⟩ := A.atom_partition ⟨y,hy⟩
  refine ⟨A.AtomIndex F,Fintype.ofFinite _,⟨C,hC⟩,⟨D,hD⟩,?_,P,?_⟩
  · intro he
    have he' : C = D := congrArg Subtype.val he
    exact hn (hC.subset_of_mem h.2.2 hxC hx (he'.symm ▸ hyD))
  intro i
  rw [hP]
  exact i.property.irreducible

#print axioms exists_atom
#print axioms atom_partition
#print axioms Detaches.partition
end Winter.Cloud




