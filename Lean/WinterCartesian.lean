import WinterTwoLevel
import WinterMatchedProduct
import Mathlib.Order.BooleanSubalgebra

/-!
Binary coordinates and Cartesian factors of two-level configurations.
The set proposed as a factor is initially an arbitrary subset of labels.
No hereditary extension property is needed.
-/
noncomputable section
open scoped Classical Pointwise
open AffineExtension Set

namespace Winter.Cloud

variable {L : Type*} {A : Cloud L} {S T U : Finset L} {x y a b : L}

/-- All binary affine coordinates, with arbitrary ambient representatives. -/
def Coord (A : Cloud L) (S : Finset L) (u : Func L) : Prop :=
  u ∈ A.V ∧ ∀ z ∈ S, u z = 0 ∨ u z = 1

theorem Coord.effect {u : Func L} (h : A.Coord S u) : Effect S u := by
  intro i hi
  rcases h.2 i hi with e | e <;> simp [e]

theorem Coord.flip {u : Func L} (h : A.Coord S u) : A.Coord S (1-u) := by
  refine ⟨A.V.sub_mem A.unit h.1, fun i hi => ?_⟩
  rcases h.2 i hi with e | e <;> simp [e]

/-- Positivity on binary coordinates tests positivity on all affine forms
on a two-level configuration. No condition on the number of labels. -/
theorem TwoLevel.positive (ht : A.TwoLevel S) (φ : Func L →ₗ[ℝ] ℝ)
    (hz : ∀ u ∈ A.V, (∀ i ∈ S, u i = 0) → φ u = 0)
    (hb : ∀ u, A.Coord S u → 0 ≤ φ u)
    (u : Func L) (hu : u ∈ A.V) (hp : ∀ i ∈ S, 0 ≤ u i) : 0 ≤ φ u := by
  by_cases hall : ∀ i ∈ S, u i = 0
  · exact (hz u hu hall).ge
  push Not at hall
  obtain ⟨i,hi,hn⟩ := hall
  obtain ⟨r,hr,hs,hr1⟩ : ∃ r, A.Coord S r ∧ (∀ z ∈ S, u z = 0 → r z = 0) ∧
      ∃ z ∈ S, r z = 1 := by
    by_cases ex : ∃ z ∈ S, u z = 0
    · obtain ⟨z,hz',he⟩ := ex
      have hx := A.zeros hu hp hz' he
      obtain ⟨G,hg,hsub⟩ := A.over hx ⟨hx.1,fun h => hn (Finset.mem_filter.mp (h hi)).2⟩
      obtain ⟨r,hr,h0,h1⟩ := ht hg
      obtain ⟨j,hj⟩ := Finset.sdiff_nonempty.mpr hg.2.1.2
      obtain ⟨hj,hj'⟩ := Finset.mem_sdiff.mp hj
      exact ⟨r,⟨hr,fun k hk => if h : k ∈ G then Or.inl (h0 k h) else Or.inr (h1 k hk h)⟩,
        fun k hk he => h0 _ (hsub (Finset.mem_filter.mpr ⟨hk,he⟩)),j,hj,h1 j hj hj'⟩
    exact ⟨1,⟨A.unit,fun _ _ => Or.inr rfl⟩,fun j hj he => (ex ⟨j,hj,he⟩).elim,i,hi,rfl⟩
  obtain ⟨k,hk,hmin⟩ := (S.filter fun j => r j = 1).exists_min_image u
    (Finset.filter_nonempty_iff.mpr hr1)
  obtain ⟨hk,hk'⟩ := Finset.mem_filter.mp hk
  let v := u - u k • r
  have hv := A.V.sub_mem hu (A.V.smul_mem (u k) hr.1)
  have hvp (j) (hj : j ∈ S) : 0 ≤ v j := by
    rcases hr.2 j hj with e | e
    · simpa [v,e] using hp j hj
    simpa [v,e] using hmin j (Finset.mem_filter.mpr ⟨hj,e⟩)
  have hsmall : S.filter (fun j => v j ≠ 0) ⊂ S.filter (fun j => u j ≠ 0) := by
    constructor
    · intro j hj
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hj,fun e => hj' (by simp [v,e,hs j hj e])⟩
    intro he
    have hn' : u k ≠ 0 := fun e => one_ne_zero (hk'.symm.trans (hs k hk e))
    exact (Finset.mem_filter.mp (he (Finset.mem_filter.mpr ⟨hk,hn'⟩))).2 (by simp [v,hk'])
  have ih := TwoLevel.positive ht φ hz hb v hv hvp
  unfold v at ih
  rw [map_sub,map_smul,smul_eq_mul] at ih
  exact (mul_nonneg (hp k hk) (hb r hr)).trans (sub_nonneg.mp ih)
termination_by (S.filter fun j => u j ≠ 0).card
decreasing_by exact Finset.card_lt_card hsmall

theorem TwoLevel.determine (ht : A.TwoLevel S) (hn : S.Nonempty) (φ : Func L →ₗ[ℝ] ℝ)
    (hz : ∀ u ∈ A.V, (∀ i ∈ S, u i = 0) → φ u = 0)
    (hb : ∀ u, A.Coord S u → φ u = 0)
    (u : Func L) (hu : u ∈ A.V) : φ u = 0 := by
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image u hn
  let v := u - u i • (1 : Func L)
  have hv := A.V.sub_mem hu (A.V.smul_mem (u i) A.unit)
  have hp (j) (hj : j ∈ S) : 0 ≤ v j := by simpa [v] using hmin j hj
  have hl := ht.positive φ hz (fun r hr => (hb r hr).ge) v hv hp
  have hr := ht.positive (-φ) (fun r hr h => by simp [hz r hr h])
    (fun r hr => by simp [hb r hr]) v hv hp
  have h1 := hb 1 ⟨A.unit,fun _ _ => Or.inr rfl⟩
  simp [v,h1] at hl hr
  exact le_antisymm hr hl

def atLabel (x : L) : Func L →ₗ[ℝ] ℝ :=
  LinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) x

theorem TwoLevel.separate (ht : A.TwoLevel S) (hr : A.Reached S) (hx : x ∈ S) (hy : y ∈ S)
    (h : ∀ u, A.Coord S u → u x = u y) : x = y := by
  by_contra hn
  obtain ⟨g,hg,h0,hp⟩ := A.exposed x (A.inside hr hx)
  have he : g x - g y = 0 := ht.determine ⟨x,hx⟩ (atLabel x - atLabel y)
    (fun u _ hu => sub_eq_zero.mpr ((hu _ hx).trans (hu _ hy).symm))
    (fun u hu => sub_eq_zero.mpr (h u hu)) g hg
  linarith [hp _ (A.inside hr hy) (Ne.symm hn)]

/-- A normalized functional taking binary values on all the binary
coordinates is evaluation at an actual label. -/
theorem TwoLevel.realize (ht : A.TwoLevel S) (hn : S.Nonempty) (φ : Func L →ₗ[ℝ] ℝ)
    (hz : ∀ u ∈ A.V, (∀ i ∈ S, u i = 0) → φ u = 0) (h1 : φ 1 = 1)
    (hb : ∀ u, A.Coord S u → φ u = 0 ∨ φ u = 1) :
    ∃ x ∈ S, ∀ u ∈ A.V, φ u = u x := by
  by_contra! h
  have aux (i) (hi : i ∈ S) : ∃ r, A.Coord S r ∧ r i = 1 ∧ φ r = 0 := by
    have hd : ∃ r, A.Coord S r ∧ φ r ≠ r i := by
      by_contra! he
      obtain ⟨u,hu,hu'⟩ := h i hi
      exact hu' (sub_eq_zero.mp (ht.determine hn (φ - atLabel i)
        (fun v hv e => sub_eq_zero.mpr ((hz v hv e).trans (e i hi).symm))
        (fun v hv => sub_eq_zero.mpr (he v hv)) u hu))
    obtain ⟨r,hr,he⟩ := hd
    rcases hb r hr with h0 | h0
    · exact ⟨r,hr,(hr.2 i hi).resolve_left (fun e => he (h0.trans e.symm)),h0⟩
    have hi' := (hr.2 i hi).resolve_right (fun e => he (h0.trans e.symm))
    exact ⟨1-r,hr.flip,by simp [hi'],by simp [h1,h0]⟩
  choose! r hr he hv using aux
  have hp := ht.positive φ hz (fun v h' => (hb v h').elim (fun e => e.ge)
    (fun e => zero_le_one.trans_eq e.symm)) ((∑ i ∈ S, r i)-1)
    (A.V.sub_mem (A.V.sum_mem fun i hi => (hr i hi).1) A.unit) (by
      intro j hj
      rw [Pi.sub_apply,Finset.sum_apply,Pi.one_apply]
      exact sub_nonneg.mpr ((he j hj).symm.trans_le (Finset.single_le_sum
        (f := fun i => r i j) (fun i hi => ((hr i hi).effect j hj).1) hj)))
  rw [map_sub,map_sum,h1,Finset.sum_eq_zero hv] at hp
  norm_num at hp

#print axioms TwoLevel.realize

/-- At a fixed base vertex, a proposed factor is recognized by the
patterns it realizes on the coordinates varying along it. -/
structure Partners (A : Cloud L) (S : Finset L) (b : L) (T : Finset L) : Prop where
  sub : T ⊆ S
  base : b ∈ T
  matchLabel : ∀ x ∈ S, ∃ y ∈ T, A.Aligned S T x y

abbrev Moving (A : Cloud L) (S : Finset L) := {u : Func L // A.Coord S u ∧ Varies S u}

def moves (A : Cloud L) (S T : Finset L) : Set (A.Moving S) :=
  {u | Varies T u.val}

theorem Aligned.splice (h : A.Aligned S T x a) (ht : A.TwoLevel S)
    (hs : T ⊆ S) (hx : x ∈ S) (ha : a ∈ T) (hy : y ∈ T) :
    ∃ z ∈ A.fibre S T y, ∀ u ∈ A.V, u z = u x + u y - u a := by
  let φ := atLabel x + atLabel y - atLabel a
  have hφ (u) : φ u = u x + u y - u a := rfl
  have hz : ∀ u ∈ A.V, (∀ i ∈ S, u i = 0) → φ u = 0 :=
    fun u _ e => by rw [hφ,e _ hx,e _ (hs hy),e _ (hs ha)]; ring
  have hb (u) (hu : A.Coord S u) : φ u = 0 ∨ φ u = 1 := by
    rw [hφ]
    by_cases hv : Varies T u
    · rw [h u hu.1 hu.2 hv,add_sub_cancel_left]
      exact hu.2 _ (hs hy)
    have e : u y = u a := by_contra fun ne => hv ⟨y,hy,a,ha,ne⟩
    rw [e,add_sub_cancel_right]
    exact hu.2 _ hx
  obtain ⟨z,hm,he⟩ := ht.realize ⟨x,hx⟩ φ hz (by rw [hφ]; simp) hb
  refine ⟨z,Finset.mem_filter.mpr ⟨hm,?_⟩,fun u hu => (he u hu).symm⟩
  intro u hu hb' hv
  rw [← he u hu,hφ,h u hu hb' hv,add_sub_cancel_left]

theorem no_vary_fibre {u : Func L} (hu : A.Coord S u)
    (hv : Varies T u) (b : L) : ¬ Varies (A.fibre S T b) u := by
  rintro ⟨i,hi,j,hj,hne⟩
  exact hne (((Finset.mem_filter.mp hi).2 u hu.1 hu.2 hv).trans
    ((Finset.mem_filter.mp hj).2 u hu.1 hu.2 hv).symm)

namespace Partners
variable (h : A.Partners S b T)
include h

theorem mem_iff (ht : A.TwoLevel S) (hr : A.Reached S) :
    x ∈ T ↔ x ∈ S ∧ ∀ u, A.Coord S u → ¬ Varies T u → u x = u b := by
  constructor
  · exact fun hx => ⟨h.sub hx,fun u _ hv => by_contra fun e => hv ⟨x,hx,b,h.base,e⟩⟩
  rintro ⟨hx,hh⟩
  obtain ⟨y,hy,he⟩ := h.matchLabel _ hx
  suffices x = y by rwa [this]
  apply ht.separate hr hx (h.sub hy)
  intro u hu
  by_cases hv : Varies T u
  · exact he u hu.1 hu.2 hv
  exact (hh u hu hv).trans (by_contra fun e => hv ⟨b,h.base,y,hy,e⟩)

theorem dual (ht : A.TwoLevel S) : A.Partners S b (A.fibre S T b) := by
  refine ⟨Finset.filter_subset _ _,mem_fibre (h.sub h.base),?_⟩
  intro x hx
  obtain ⟨a,ha,he⟩ := h.matchLabel x hx
  obtain ⟨z,hz,heq⟩ := he.splice ht h.sub hx ha h.base
  refine ⟨z,hz,?_⟩
  intro u hu hb hv
  have eu : u b = u a := by_contra fun e =>
    no_vary_fibre ⟨hu,hb⟩ ⟨b,h.base,a,ha,e⟩ b hv
  rw [heq _ hu,eu,add_sub_cancel_right]

theorem varies_dual (ht : A.TwoLevel S) {u : Func L} (hu : A.Coord S u) :
    Varies (A.fibre S T b) u ↔ Varies S u ∧ ¬ Varies T u := by
  constructor
  · rintro hv
    obtain ⟨i,hi,j,hj,hn⟩ := hv
    exact ⟨⟨i,(Finset.mem_filter.mp hi).1,j,(Finset.mem_filter.mp hj).1,hn⟩,
      fun hv => no_vary_fibre hu hv b ⟨i,hi,j,hj,hn⟩⟩
  rintro ⟨⟨i,hi,j,hj,hn⟩,hv⟩
  have aux (x) (hx : x ∈ S) : ∃ z ∈ A.fibre S T b, u z = u x := by
    obtain ⟨a,ha,he⟩ := h.matchLabel x hx
    obtain ⟨z,hz,heq⟩ := he.splice ht h.sub hx ha h.base
    have eu : u b = u a := by_contra fun e => hv ⟨b,h.base,a,ha,e⟩
    exact ⟨z,hz,by rw [heq _ hu.1,eu,add_sub_cancel_right]⟩
  obtain ⟨p,hp,ep⟩ := aux i hi
  obtain ⟨q,hq,eq⟩ := aux j hj
  exact ⟨p,hp,q,hq,by rwa [ep,eq]⟩

theorem dual_dual (ht : A.TwoLevel S) (hr : A.Reached S) :
    A.fibre S (A.fibre S T b) b = T := by
  ext x
  rw [h.mem_iff ht hr]
  constructor
  · intro hx
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
    exact ⟨hx,fun u hu hv => by_contra fun hn => hn (he u hu.1 hu.2
      ((h.varies_dual ht hu).mpr ⟨⟨x,hx,b,h.sub h.base,hn⟩,hv⟩))⟩
  rintro ⟨hx,he⟩
  exact Finset.mem_filter.mpr ⟨hx, fun u hu hb hv =>
    he u ⟨hu,hb⟩ ((h.varies_dual ht ⟨hu,hb⟩).mp hv).2⟩

theorem exposed (ht : A.TwoLevel S) (hr : A.Reached S) : A.Ex T S := by
  rw [← h.dual_dual ht hr]
  exact A.fibre_ex (h.sub h.base) _

theorem intersection_label (g : A.Partners S b U) (ht : A.TwoLevel S)
    (hr : A.Reached S) (hx : x ∈ S) :
    ∃ z ∈ T ∩ U, ∀ u, A.Coord S u → Varies T u → Varies U u → u x = u z := by
  obtain ⟨y,hy,hxy⟩ := h.matchLabel x hx
  obtain ⟨z,hz,hyz⟩ := g.matchLabel y (h.sub hy)
  have hzt : z ∈ T := by
    refine (h.mem_iff ht hr).mpr ⟨g.sub hz,?_⟩
    intro u hu hv
    by_cases hvar : Varies U u
    · exact (hyz u hu.1 hu.2 hvar).symm.trans (((h.mem_iff ht hr).mp hy).2 u hu hv)
    exact by_contra fun e => hvar ⟨z,hz,b,g.base,e⟩
  exact ⟨z,Finset.mem_inter.mpr ⟨hzt,hz⟩,fun u hu hv hw =>
    (hxy _ hu.1 hu.2 hv).trans (hyz _ hu.1 hu.2 hw)⟩

theorem inter (g : A.Partners S b U) (ht : A.TwoLevel S) (hr : A.Reached S) :
    A.Partners S b (T ∩ U) := by
  refine ⟨Finset.Subset.trans Finset.inter_subset_left h.sub,
    Finset.mem_inter.mpr ⟨h.base,g.base⟩,?_⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := h.intersection_label g ht hr hx
  refine ⟨z,hz,?_⟩
  rintro u hu hb ⟨i,hi,j,hj,e⟩
  obtain ⟨hit,hiu⟩ := Finset.mem_inter.mp hi
  obtain ⟨hjt,hju⟩ := Finset.mem_inter.mp hj
  exact he u ⟨hu,hb⟩ ⟨i,hit,j,hjt,e⟩ ⟨i,hiu,j,hju,e⟩

theorem moves_dual (ht : A.TwoLevel S) :
    A.moves S (A.fibre S T b) = (A.moves S T)ᶜ := by
  ext u
  exact (h.varies_dual ht u.property.1).trans (and_iff_right u.property.2)

theorem moves_inter (g : A.Partners S b U) (ht : A.TwoLevel S) (hr : A.Reached S) :
    A.moves S (T ∩ U) = A.moves S T ∩ A.moves S U := by
  ext u
  constructor
  · rintro ⟨i,hi,j,hj,e⟩
    obtain ⟨hit,hiu⟩ := Finset.mem_inter.mp hi
    obtain ⟨hjt,hju⟩ := Finset.mem_inter.mp hj
    exact ⟨⟨i,hit,j,hjt,e⟩,⟨i,hiu,j,hju,e⟩⟩
  rintro ⟨hv,hw⟩
  obtain ⟨i,hi,j,hj,hn⟩ := u.property.2
  obtain ⟨p,hp,ep⟩ := h.intersection_label g ht hr hi
  obtain ⟨q,hq,eq⟩ := h.intersection_label g ht hr hj
  exact ⟨p,hp,q,hq,fun e =>
    hn (((ep _ u.property.1 hv hw).trans e).trans (eq _ u.property.1 hv hw).symm)⟩

theorem moves_subset_iff (g : A.Partners S b U) (ht : A.TwoLevel S) (hr : A.Reached S) :
    A.moves S T ⊆ A.moves S U ↔ T ⊆ U := by
  constructor
  · intro hs z hz
    refine (g.mem_iff ht hr).mpr ⟨h.sub hz,?_⟩
    intro u hu hv
    by_contra hn
    exact hv (hs (a := ⟨u,hu,z,h.sub hz,b,h.sub h.base,hn⟩) ⟨z,hz,b,h.base,hn⟩)
  rintro hs u ⟨i,hi,j,hj,e⟩
  exact ⟨i,hs hi,j,hs hj,e⟩

end Partners

/-- The coordinate supports of all factors through one base vertex form
a Boolean subalgebra. The support map reflects and preserves inclusion. -/
def factorAlgebra (ht : A.TwoLevel S) (hr : A.Reached S) (hb : b ∈ S) :
    BooleanSubalgebra (Set (A.Moving S)) where
  carrier := {D | ∃ T, A.Partners S b T ∧ A.moves S T = D}
  infClosed' := by
    rintro _ ⟨T,h,rfl⟩ _ ⟨U,g,rfl⟩
    exact ⟨_,h.inter g ht hr,h.moves_inter g ht hr⟩
  compl_mem' := by
    rintro _ ⟨T,h,rfl⟩
    exact ⟨_,h.dual ht,h.moves_dual ht⟩
  supClosed' := by
    rintro _ ⟨T,h,rfl⟩ _ ⟨U,g,rfl⟩
    have k := (h.dual ht).inter (g.dual ht) ht hr
    refine ⟨_,k.dual ht,?_⟩
    rw [k.moves_dual ht,(h.dual ht).moves_inter (g.dual ht) ht hr,h.moves_dual ht,
      g.moves_dual ht]
    rw [← Set.compl_union, compl_compl]
    rfl
  bot_mem' := by
    have h : A.Partners S b S :=
      ⟨Finset.Subset.refl _,hb,fun x hx => ⟨x,hx,fun _ _ _ _ => rfl⟩⟩
    refine ⟨_,h.dual ht,?_⟩
    rw [h.moves_dual ht,show A.moves S S = Set.univ from Set.eq_univ_of_forall
      (fun u => u.property.2)]
    exact Set.compl_univ

theorem factors_finite (ht : A.TwoLevel S) (hr : A.Reached S) (hb : b ∈ S) :
    (factorAlgebra ht hr hb : Set (Set (A.Moving S))).Finite := by
  refine (S.powerset.finite_toSet.image (A.moves S)).subset ?_
  rintro _ ⟨T,h,rfl⟩
  exact ⟨T,Finset.mem_powerset.mpr h.sub,rfl⟩

#print axioms Partners.dual_dual
#print axioms Partners.inter
#print axioms factorAlgebra
#print axioms factors_finite
end Winter.Cloud

namespace Winter.Cloud

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P S T : Finset E} {x y b a : E}

theorem Aligned.splice_point (h : (polytope P).Aligned S T x a)
    (ht : (polytope P).TwoLevel S) (hs : T ⊆ S) (hx : x ∈ S)
    (ha : a ∈ T) (hy : y ∈ T) : x+y-a ∈ (polytope P).fibre S T y := by
  obtain ⟨z,hz,he⟩ := h.splice ht hs hx ha hy
  suffices x+y-a = z by rw [this]; exact hz
  by_contra hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.mpr hn)
  have hi := he (fun x => l x) ⟨l,0,by simp⟩
  rw [map_sub,map_sub,map_add] at hl
  linarith

theorem Partners.sum (h : (polytope P).Partners S b T) (ht : (polytope P).TwoLevel S) :
    ((polytope P).fibre S T b : Set E) + (T : Set E) = (fun z => b + z) '' (S : Set E) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
    have ha : (polytope P).Aligned S T x b := hx'
    exact ⟨x+y-b,(Finset.mem_filter.mp (ha.splice_point ht h.sub hx h.base hy)).1,
      by change b+(x+y-b) = x+y; abel⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨a,ha,he⟩ := h.matchLabel _ hx
  exact mem_add.mpr ⟨x+b-a,he.splice_point ht h.sub hx ha h.base,a,ha,
    by change x+b-a+a = b+x; abel⟩

/-- The converse does not need the two-level hypothesis or independent
directions. The equality on vertex sets is essential. -/
theorem Partners.of_sum (P : Finset E) (hs : T ⊆ S) (hb : b ∈ T)
    {B : Set E} (he : B + (T : Set E) = (fun z => b + z) '' (S : Set E)) :
    (polytope P).Partners S b T := by
  refine ⟨hs,hb,?_⟩
  intro x hx
  have hm : b + x ∈ B + (T : Set E) := by rw [he]; exact ⟨x,hx,rfl⟩
  obtain ⟨p,hp,a,ha,epa⟩ := mem_add.mp hm
  refine ⟨a,ha,?_⟩
  rintro u hu hb' ⟨i,hi,j,hj,hne⟩
  obtain ⟨l,c,hl⟩ := hu
  have aux (y) (hy : y ∈ T) : u x + u y - u a = 0 ∨ u x + u y - u a = 1 := by
    have hy' : p + y ∈ B + (T : Set E) := mem_add.mpr ⟨p,hp,y,hy,rfl⟩
    rw [he] at hy'
    obtain ⟨z,hz,ez⟩ := hy'
    change b+z = p+y at ez
    have h1 := congrArg l epa
    have h2 := congrArg l ez
    simp only [map_add] at h1 h2
    rw [show u x + u y - u a = u z by linarith [hl x,hl y,hl a,hl z]]
    exact hb' z hz
  rcases hb' i (hs hi) with h | h <;> rcases hb' j (hs hj) with k | k <;>
    rcases aux i hi with e | e <;> rcases aux j hj with f | f <;> grind

theorem partners_iff_sum (ht : (polytope P).TwoLevel S) (hs : T ⊆ S) (hb : b ∈ T) :
    (polytope P).Partners S b T ↔
      ∃ B : Set E, B + (T : Set E) = (fun z => b + z) '' (S : Set E) :=
  ⟨fun h => ⟨_,h.sum ht⟩,fun ⟨_,he⟩ => Partners.of_sum P hs hb he⟩

private theorem vanish_dir {B : Set E} {u : E → ℝ} (hu : u ∈ affineSpace E)
    (hb : b ∈ B) (he : ∀ x ∈ B, u x = u b) {d : E} (hd : d ∈ vectorSpan ℝ B) :
    u d = u 0 := by
  obtain ⟨l,c,hl⟩ := hu
  have hh : vectorSpan ℝ B ≤ l.ker := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hb,Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    change l (x-b) = 0
    rw [map_sub]
    linarith [hl x,hl b,he x hx]
  rw [hl,hl,map_zero,show l d = 0 from hh hd]

theorem TwoLevel.direction_disjoint (ht : (polytope P).TwoLevel S)
    (hs : T ⊆ S) (hb : b ∈ T) :
    Disjoint (vectorSpan ℝ ((polytope P).fibre S T b : Set E))
      (vectorSpan ℝ (T : Set E)) := by
  rw [Submodule.disjoint_def]
  intro d hd hd'
  have eq (u) (hu : u ∈ (polytope P).V) : u d = u 0 := by
    apply sub_eq_zero.mp
    refine ht.determine ⟨b,hs hb⟩ (atLabel d - atLabel 0) ?_ ?_ u hu
    · intro v hv he
      exact sub_eq_zero.mpr (vanish_dir hv hb
        (fun x hx => (he x (hs hx)).trans (he b (hs hb)).symm) hd')
    intro v hv
    apply sub_eq_zero.mpr
    by_cases hvar : Varies T v
    · exact vanish_dir hv.1 (mem_fibre (hs hb))
        (fun x hx => (Finset.mem_filter.mp hx).2 v hv.1 hv.2 hvar) hd
    exact vanish_dir hv.1 hb (fun x hx => by_contra fun e => hvar ⟨x,hx,b,hb,e⟩) hd'
  by_contra hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ hn
  have hi := eq (fun x => l x) ⟨l,0,by simp⟩
  simp [hl] at hi

/-- The proposed factor and the canonical complementary fibre are exposed,
have independent directions, and generate the whole body by addition. -/
theorem Partners.product (h : (polytope P).Partners S b T) (ht : (polytope P).TwoLevel S)
    (hr : (polytope P).Reached S) :
    ∃ B : Finset E, (polytope P).Ex T S ∧ (polytope P).Ex B S ∧ b ∈ B ∧
      Disjoint (vectorSpan ℝ (B : Set E)) (vectorSpan ℝ (T : Set E)) ∧
      convexHull ℝ (B : Set E) + convexHull ℝ (T : Set E) =
        (AffineEquiv.constVAdd ℝ E b) '' convexHull ℝ (S : Set E) := by
  refine ⟨_,h.exposed ht hr,(polytope P).fibre_ex (h.sub h.base) T,mem_fibre (h.sub h.base),
    ht.direction_disjoint h.sub h.base,?_⟩
  rw [← convexHull_add,h.sum ht]
  exact ((AffineEquiv.constVAdd ℝ E b).toAffineMap.image_convexHull _).symm

#print axioms partners_iff_sum
#print axioms Partners.product
end Winter.Cloud
