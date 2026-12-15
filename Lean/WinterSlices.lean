import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Exposed
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Mixed slices and product facets in the equality problem.

Heights are the first coordinate. All dimensions below are the actual finranks
of direction spaces. All faces in the lifting theorem are Mathlib exposed sets.
-/

noncomputable section
open Set Module
namespace WinterSlices

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

def cut (K : Set (ℝ × E)) (t : ℝ) : Set E := {x | (t,x) ∈ K}

def mixed (K : Set (ℝ × E)) : Prop :=
  (cut K 0).Nonempty ∧ (cut K 1).Nonempty

def layers (A B : Set E) : Set (ℝ × E) :=
  convexHull ℝ (({0} ×ˢ A) ∪ ({1} ×ˢ B))

/-- The section of the actual convex hull, including both endpoint heights. -/
theorem cut_layers {A B : Set E} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hA' : A.Nonempty) (hB' : B.Nonempty) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cut (layers A B) t = {z | ∃ x ∈ A, ∃ y ∈ B, (1-t) • x + t • y = z} := by
  unfold layers
  rw [((convex_singleton (0 : ℝ)).prod hA).convexHull_union
    ((convex_singleton (1 : ℝ)).prod hB)
    ((singleton_nonempty _).prod hA') ((singleton_nonempty _).prod hB')]
  ext z
  change (t,z) ∈ convexJoin ℝ _ _ ↔ _
  rw [mem_convexJoin]
  constructor
  · rintro ⟨⟨s,x⟩, ⟨hs,hx⟩, ⟨r,y⟩, ⟨hr,hy⟩, a,b,_,_,hab,h⟩
    change s = 0 at hs
    change r = 1 at hr
    subst s r
    have hb := congrArg Prod.fst h
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, mul_one, zero_add] at hb
    have ha : a = 1-t := by linarith
    exact ⟨x,hx,y,hy,by rw [← ha, ← hb]; exact congrArg Prod.snd h⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    refine ⟨(0,x),⟨rfl,hx⟩,(1,y),⟨rfl,hy⟩,1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,?_⟩
    exact Prod.ext (by simp) rfl

theorem mixed.nonempty {K : Set (ℝ × E)} (h : mixed K) (hK : Convex ℝ K)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (cut K t).Nonempty := by
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨b,hb⟩ := h.2
  have hm := hK (show ((0:ℝ),a) ∈ K from ha) (show ((1:ℝ),b) ∈ K from hb)
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t = 1)
  exact ⟨_, by simpa [cut, Prod.smul_mk, Prod.mk_add_mk] using hm⟩

def adim (A : Set E) : ℕ := finrank ℝ (vectorSpan ℝ A)

private def prodSplit (A : Submodule ℝ E) (B : Submodule ℝ F) :
    A.prod B ≃ₗ[ℝ] (A × B) where
  toFun z := (⟨z.val.1,z.property.1⟩, ⟨z.val.2,z.property.2⟩)
  invFun z := ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem adim_prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {A : Set E} {B : Set F} (ha : A.Nonempty) (hb : B.Nonempty) :
    adim (A ×ˢ B) = adim A + adim B := by
  unfold adim
  rw [vectorSpan_prod_eq ha hb, (prodSplit _ _).finrank_eq, finrank_prod]

private theorem span_by_cut {K : Set (ℝ × E)} (hK : Convex ℝ K)
    {p q : ℝ × E} (hp : p ∈ K) (hq : q ∈ K) (hp0 : p.1 = 0) (hq1 : q.1 = 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    vectorSpan ℝ K =
    vectorSpan ℝ ({t} ×ˢ cut K t) ⊔ Submodule.span ℝ {q-p} := by
  let H := vectorSpan ℝ ({t} ×ˢ cut K t)
  let W := H ⊔ Submodule.span ℝ {q-p}
  have hHW : H ≤ W := le_sup_left
  have hd : q-p ∈ W := (show Submodule.span ℝ {q-p} ≤ W from le_sup_right)
      (Submodule.subset_span rfl)
  have hcut : ∀ z : ℝ × E, z ∈ K → z.1 = t → z ∈ {t} ×ˢ cut K t := by
    rintro ⟨s,x⟩ hz (hst : s = t)
    subst s
    exact ⟨rfl,hz⟩
  have hz : ∀ z : ℝ × E, z ∈ K → z.1 = t → z-p ∈ W := by
    intro z hzk hzt
    let c := (1-t) • p + t • q
    have hc : c ∈ K := hK hp hq (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hc' : c.1 = t := by simp [c,hp0,hq1]
    have hz' : z-c ∈ H := vsub_mem_vectorSpan ℝ (hcut z hzk hzt) (hcut c hc hc')
    have he : z-p = (z-c) + t • (q-p) := by dsimp [c]; module
    rw [he]
    exact W.add_mem (hHW hz') (W.smul_mem _ hd)
  apply le_antisymm
  · rw [vectorSpan_eq_span_vsub_set_right ℝ hp, Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    change x-p ∈ W
    have line : ∀ y ∈ K, y-p ∈ W → ∀ a : ℝ, 0 < a → a ≤ 1 →
        ((1-a) • y + a • x).1 = t → x-p ∈ W := by
      intro y hy hyp a ha ha' hxt
      have hm := hz _ (hK hy hx (sub_nonneg.mpr ha') ha.le (by ring)) hxt
      apply (W.smul_mem_iff ha.ne').mp
      have he : a • (x-p) = ((1-a) • y + a • x-p) - (1-a) • (y-p) := by module
      rw [he]
      exact W.sub_mem hm (W.smul_mem _ hyp)
    rcases le_total t x.1 with hl | hl
    · have hx0 : 0 < x.1 := ht.1.trans_le hl
      apply line p hp (by simp) (t/x.1) (div_pos ht.1 hx0) ((div_le_one hx0).mpr hl)
      simp [hp0, div_mul_cancel₀ _ hx0.ne']
    · have hx1 : 0 < 1-x.1 := sub_pos.mpr (hl.trans_lt ht.2)
      apply line q hq hd ((1-t)/(1-x.1)) (div_pos (sub_pos.mpr ht.2) hx1)
        ((div_le_one hx1).mpr (by linarith))
      simp only [Prod.fst_add, Prod.smul_fst, hq1, smul_eq_mul]
      field_simp
      ring
  · refine sup_le (vectorSpan_mono ℝ ?_) (Submodule.span_le.mpr ?_)
    · rintro ⟨s,y⟩ ⟨hs,hy⟩
      change s = t at hs
      subst s
      exact hy
    · exact singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ hq hp)

/-- Every interior cut drops dimension by exactly one, even for a mixed subface
whose bottom is not a facet and whose layers have different dimensions. -/
theorem adim_cut [FiniteDimensional ℝ E] {K : Set (ℝ × E)}
    (hK : Convex ℝ K) (hk : mixed K) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    adim K = adim (cut K t) + 1 := by
  obtain ⟨a,ha⟩ := hk.1
  obtain ⟨b,hb⟩ := hk.2
  have hn := hk.nonempty hK (Ioo_subset_Icc_self ht)
  have he := span_by_cut hK (p := (0,a)) (q := (1,b)) ha hb rfl rfl ht
  have hnot : ((1 : ℝ), b) - (0,a) ∉ vectorSpan ℝ ({t} ×ˢ cut K t) := by
    rw [vectorSpan_prod_eq (singleton_nonempty t) hn, vectorSpan_singleton]
    simp [Submodule.mem_prod]
  change finrank ℝ (vectorSpan ℝ K) = _
  rw [he, Submodule.finrank_sup_span_singleton hnot]
  change adim ({t} ×ˢ cut K t) + 1 = _
  rw [adim_prod (singleton_nonempty t) hn]
  simp [adim, vectorSpan_singleton]

/-- The product over the common height parameter. -/
def sync (K : Set (ℝ × E)) (T : Set (ℝ × F)) : Set (ℝ × E × F) :=
  {z | (z.1,z.2.1) ∈ K ∧ (z.1,z.2.2) ∈ T}

variable {K L : Set (ℝ × E)} {T : Set (ℝ × F)}

omit [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] in
theorem cut_sync (K : Set (ℝ × E)) (T : Set (ℝ × F)) (t : ℝ) :
    cut (sync K T) t = cut K t ×ˢ cut T t := rfl

omit [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] in
theorem mixed.sync (hk : mixed K) (ht : mixed T) : mixed (WinterSlices.sync K T) :=
  ⟨hk.1.prod ht.1, hk.2.prod ht.2⟩

theorem convex_sync (hK : Convex ℝ K) (hT : Convex ℝ T) : Convex ℝ (sync K T) := by
  intro x hx y hy a b ha hb hab
  exact ⟨hK hx.1 hy.1 ha hb hab, hT hx.2 hy.2 ha hb hab⟩

set_option maxHeartbeats 1000000 in
theorem adim_sync [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hK : Convex ℝ K) (hT : Convex ℝ T) (hk : mixed K) (ht : mixed T) :
    adim (sync K T) + 1 = adim K + adim T := by
  have ht' : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hs := Ioo_subset_Icc_self ht'
  rw [adim_cut (convex_sync hK hT) (hk.sync ht) ht', cut_sync,
    adim_prod (hk.nonempty hK hs) (ht.nonempty hT hs), adim_cut hK hk ht', adim_cut hT ht ht']
  rw [Nat.add_right_comm _ (adim (cut T (1/2))) 1, Nat.add_assoc _ (adim (cut T (1/2))) 1]

section Exposed

variable [TopologicalSpace E] [TopologicalSpace F]

/-- A face exposed on a single factor lifts to an exposed face. Its support
value is attained because even the bottom slices of both factors are nonempty. -/
theorem lift_exposed (hl : mixed L) (ht : mixed T) (he : IsExposed ℝ K L) :
    IsExposed ℝ (sync K T) (sync L T) := by
  obtain ⟨a,ha⟩ := hl.1
  obtain ⟨b,hb⟩ := ht.1
  change ((0:ℝ),a) ∈ L at ha
  change ((0:ℝ),b) ∈ T at hb
  have ha' := he.subset ha
  obtain ⟨u,hu⟩ := he ⟨_,ha⟩
  let pr : ℝ × E × F →L[ℝ] ℝ × E :=
    (ContinuousLinearMap.fst ℝ ℝ (E × F)).prod
      ((ContinuousLinearMap.fst ℝ E F).comp (ContinuousLinearMap.snd ℝ ℝ (E × F)))
  intro _
  refine ⟨u.comp pr, ?_⟩
  rw [hu] at ha ⊢
  ext z
  constructor
  · intro hz
    exact ⟨⟨hz.1.1,hz.2⟩,fun _ hw => hz.1.2 _ hw.1⟩
  · intro hz
    exact ⟨⟨hz.1.1,fun x hx => (ha.2 x hx).trans
      (hz.2 (0,a,b) ⟨ha',hb⟩)⟩,hz.1.2⟩

/-- In positive dimension, a nonempty exposed face of relative codimension one. -/
def facet (K L : Set E) : Prop :=
  L.Nonempty ∧ IsExposed ℝ K L ∧ adim L + 1 = adim K

/-- Mixed facets remain facets after replacing *any* mixed factor by a mixed
subface. No full-dimensionality of either individual endpoint layer is needed. -/
theorem lift_facet [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hK : Convex ℝ K) (hT : Convex ℝ T) (hk : mixed K) (hl : mixed L) (ht : mixed T)
    (h : facet K L) : facet (sync K T) (sync L T) := by
  obtain ⟨a,ha⟩ := (hl.sync ht).1
  refine ⟨⟨(0,a),ha⟩,lift_exposed hl ht h.2.1,?_⟩
  have h₁ := adim_sync hK hT hk ht
  have h₂ := adim_sync (h.2.1.convex hK) hT hl ht
  have h₃ := h.2.2
  omega

end Exposed

section Product

private theorem constant_vanishes {S : Set E} (hs : S.Nonempty)
    (hv : vectorSpan ℝ S = ⊤) (f : E →ₗ[ℝ] ℝ)
    (hf : ∀ x ∈ S, ∀ y ∈ S, f x = f y) (x : E) : f x = 0 := by
  obtain ⟨a,ha⟩ := hs
  have h : vectorSpan ℝ S ≤ LinearMap.ker f := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ ha, Submodule.span_le]
    rintro _ ⟨b,hb,rfl⟩
    change f (b-a) = 0
    rw [map_sub, hf b hb a ha, sub_self]
  exact LinearMap.mem_ker.mp (h (by rw [hv]; exact Submodule.mem_top))

private def bit (z : ℝ) : Prop := z=0 ∨ z=1

private theorem corner {a b c d : ℝ}
    (ha : bit a) (hb : bit b) (hc : bit c) (hd : bit d)
    (he : a+d=b+c) : a=b ∨ a=c := by
  rcases ha with h|h <;> rcases hb with h'|h' <;>
    rcases hc with h''|h'' <;> rcases hd with h'''|h''' <;> first | left; linarith | right; linarith

variable {U : Set E} {V : Set F}

/-- Binary values on a spanning rectangle force the linear part to ignore
one complete block, even at heights away from that rectangle. -/
theorem binary_block (hu : U.Nonempty) (hv : V.Nonempty)
    (hU : vectorSpan ℝ U = ⊤) (hV : vectorSpan ℝ V = ⊤)
    (g : ℝ × E × F →ₗ[ℝ] ℝ) (c : ℝ)
    (hb : ∀ x ∈ U, ∀ y ∈ V, g (0,x,y)+c=0 ∨ g (0,x,y)+c=1) :
    (∀ t x x' y, g (t,x,y) = g (t,x',y)) ∨
    (∀ t x y y', g (t,x,y) = g (t,x,y')) := by
  let u := g.comp ((LinearMap.inr ℝ ℝ (E × F)).comp (LinearMap.inl ℝ E F))
  let v := g.comp ((LinearMap.inr ℝ ℝ (E × F)).comp (LinearMap.inr ℝ E F))
  have split : ∀ t x y, g (t,x,y) = g (t,0,0) + u x + v y := by
    intro t x y
    change _ = g (t,0,0) + g (0,x,0) + g (0,0,y)
    rw [← map_add, ← map_add]
    simp
  by_cases h : ∀ x ∈ U, ∀ x' ∈ U, u x = u x'
  · left
    intro t x x' y
    rw [split,split t x' y,constant_vanishes hu hU u h x,constant_vanishes hu hU u h x']
  · push Not at h
    obtain ⟨x,hx,x',hx',hn⟩ := h
    have hc : ∀ y ∈ V, ∀ y' ∈ V, v y = v y' := by
      intro y hy y' hy'
      have alt := corner (hb x hx y hy) (hb x' hx' y hy)
        (hb x hx y' hy') (hb x' hx' y' hy') (by
          rw [split 0 x y,split 0 x' y',split 0 x' y,split 0 x y']; ring)
      rw [split 0 x y,split 0 x' y,split 0 x y'] at alt
      rcases alt with he|he
      · exact (hn (by linarith)).elim
      · linarith
    right
    intro t x y y'
    rw [split,split t x y',constant_vanishes hv hV v hc y,constant_vanishes hv hV v hc y']

def projL (P : Set (ℝ × E × F)) : Set (ℝ × E) := {z | ∃ y, (z.1,z.2,y) ∈ P}
def projR (P : Set (ℝ × E × F)) : Set (ℝ × F) := {z | ∃ x, (z.1,x,z.2) ∈ P}

variable {I : Type*}

/-- Description by affine inequalities, each binary on the bottom vertex
rectangle, suffices to obtain the full fibre product identity. -/
theorem binary_sync {P : Set (ℝ × E × F)} (hu : U.Nonempty) (hv : V.Nonempty)
    (hU : vectorSpan ℝ U = ⊤) (hV : vectorSpan ℝ V = ⊤)
    (g : I → ℝ × E × F →ₗ[ℝ] ℝ) (c : I → ℝ)
    (hp : ∀ z, z ∈ P ↔ ∀ i, 0 ≤ g i z+c i)
    (hb : ∀ i, ∀ x ∈ U, ∀ y ∈ V, g i (0,x,y)+c i=0 ∨ g i (0,x,y)+c i=1) :
    P = sync (projL P) (projR P) := by
  ext ⟨t,x,y⟩
  constructor
  · intro h
    exact ⟨⟨y,h⟩,⟨x,h⟩⟩
  · rintro ⟨⟨y',hy⟩,⟨x',hx⟩⟩
    apply (hp _).mpr
    intro i
    rcases binary_block hu hv hU hV (g i) (c i) (hb i) with hl|hr
    · rw [hl t x x' y]
      exact (hp _).mp hx i
    · rw [hr t x y y']
      exact (hp _).mp hy i

end Product

#print axioms cut_layers
#print axioms adim_cut
#print axioms lift_facet
#print axioms binary_sync

end WinterSlices

