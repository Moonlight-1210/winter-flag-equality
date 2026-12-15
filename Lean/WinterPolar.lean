import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Exposed
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Polar blocks sharing a line. The two block inclusions in ℝ × E × F send the
distinguished points (1,0) to the same point. The optimal sets are actual
exposed faces and the ranks below are computed from affine direction spaces.
-/

noncomputable section
open Set Module
namespace WinterPolar

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace E] [TopologicalSpace F]

def normFace (A U : Set E) (l : E →L[ℝ] ℝ) : Prop :=
  (∀ x ∈ A, l x ≤ 1) ∧ U = {x ∈ A | l x = 1}

/-- The value at a proper supporting face of a symmetric body is positive,
even when the body is not full-dimensional in its ambient space. -/
theorem normalize {A U : Set E} (hs : ∀ x ∈ A, -x ∈ A)
    (hu : IsExposed ℝ A U) (hp : ∃ x ∈ A, x ∉ U) {h : E} (hh : h ∈ U) :
    ∃ l : E →L[ℝ] ℝ, normFace A U l ∧ l h = 1 := by
  obtain ⟨g,hg⟩ := hu ⟨_,hh⟩
  obtain ⟨z,hz,hn⟩ := hp
  rw [hg] at hh hn
  have hlt : g z < g h := by
    by_contra! h'
    exact hn ⟨hz,fun y hy => (hh.2 y hy).trans h'⟩
  have hpos : 0 < g h := by
    have hh' := hh.2 _ (hs z hz)
    rw [map_neg] at hh'
    linarith
  let l := (g h)⁻¹ • g
  have hl (x : E) : l x = g x / g h := by simp [l,div_eq_mul_inv,mul_comm]
  refine ⟨l,⟨fun x hx => (hl x).trans_le ((div_le_one hpos).mpr (hh.2 x hx)),?_⟩,?_⟩
  · rw [hg]
    ext x
    change (_ ∧ _) ↔ (_ ∧ l x = 1)
    rw [hl,div_eq_one_iff_eq hpos.ne']
    constructor
    · intro hx
      exact ⟨hx.1,le_antisymm (hh.2 _ hx.1) (hx.2 _ hh.1)⟩
    · intro hx
      exact ⟨hx.1,fun y hy => (hh.2 y hy).trans_eq hx.2.symm⟩
  · rw [hl,div_self hpos.ne']

theorem normFace.exposed {A U : Set E} {l : E →L[ℝ] ℝ}
    (h : normFace A U l) : IsExposed ℝ A U := by
  rw [h.2]
  rintro ⟨p,hp,hp'⟩
  refine ⟨l,?_⟩
  ext x
  exact ⟨fun hx => ⟨hx.1,fun y hy => (h.1 _ hy).trans_eq hx.2.symm⟩,
    fun hx => ⟨hx.1,le_antisymm (h.1 _ hx.1) (hp' ▸ hx.2 p hp)⟩⟩

/-- Saturating a linear upper bound commutes with taking convex hulls.
No closedness, finiteness or compactness is needed. -/
theorem normFace.hull {S U : Set E} {l : E →L[ℝ] ℝ}
    (h : normFace S U l) : normFace (convexHull ℝ S) (convexHull ℝ U) l := by
  let C := convexHull ℝ U
  have hC := convex_convexHull ℝ U
  have inc : S ⊆ {x | l x ≤ 1 ∧ (l x = 1 → x ∈ C)} := by
    intro x hx
    exact ⟨h.1 x hx,fun he => subset_convexHull ℝ U (by rw [h.2]; exact ⟨hx,he⟩)⟩
  have bound : convexHull ℝ S ⊆ {x | l x ≤ 1 ∧ (l x = 1 → x ∈ C)} := by
    apply convexHull_min inc
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
    change l _ ≤ 1 ∧ (l _ = 1 → _)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have h₁ : a*l x ≤ a := by nlinarith
    have h₂ : b*l y ≤ b := by nlinarith
    refine ⟨by linarith,fun he => ?_⟩
    rcases ha.eq_or_lt with za|pa
    · have : b = 1 := by linarith
      subst b
      rw [← za, zero_smul, zero_add, one_smul]
      exact hy' (by nlinarith)
    rcases hb.eq_or_lt with zb|pb
    · have : a = 1 := by linarith
      subst a
      rw [← zb, zero_smul, add_zero, one_smul]
      exact hx' (by nlinarith)
    exact hC (hx' (by nlinarith)) (hy' (by nlinarith)) ha hb hab
  refine ⟨fun x hx => (bound hx).1,Subset.antisymm ?_ (fun x hx => (bound hx.1).2 hx.2)⟩
  apply convexHull_min
  · intro x hx
    rw [h.2] at hx
    exact ⟨subset_convexHull ℝ _ hx.1,hx.2⟩
  · intro x hx y hy a b ha hb hab
    exact ⟨(convex_convexHull ℝ S) hx.1 hy.1 ha hb hab,by
      rw [map_add,map_smul,map_smul,hx.2,hy.2,smul_eq_mul,smul_eq_mul,mul_one,mul_one,hab]⟩

def left (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] :
    ℝ × E →L[ℝ] ℝ × E × F :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod
    ((ContinuousLinearMap.inl ℝ E F).comp (ContinuousLinearMap.snd ℝ ℝ E))

def right (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    ℝ × F →L[ℝ] ℝ × E × F :=
  (ContinuousLinearMap.fst ℝ ℝ F).prod
    ((ContinuousLinearMap.inr ℝ E F).comp (ContinuousLinearMap.snd ℝ ℝ F))

def glue (u : ℝ × E →L[ℝ] ℝ) (v : ℝ × F →L[ℝ] ℝ) :
    ℝ × E × F →L[ℝ] ℝ :=
  u.comp ((ContinuousLinearMap.fst ℝ ℝ (E × F)).prod
    ((ContinuousLinearMap.fst ℝ E F).comp (ContinuousLinearMap.snd ℝ ℝ (E × F)))) +
  v.comp ((ContinuousLinearMap.inr ℝ ℝ F).comp
    ((ContinuousLinearMap.snd ℝ E F).comp (ContinuousLinearMap.snd ℝ ℝ (E × F))))

variable {u : ℝ × E →L[ℝ] ℝ} {v : ℝ × F →L[ℝ] ℝ}

theorem axis (hu : u (1,0) = 1) (t : ℝ) : u (t,0) = t := by
  have he : (t,(0:E)) = t • ((1:ℝ),(0:E)) := by simp
  rw [he,map_smul,hu,smul_eq_mul,mul_one]

theorem glue_left (u : ℝ × E →L[ℝ] ℝ) (v : ℝ × F →L[ℝ] ℝ) (x : ℝ × E) :
    glue u v (left F x) = u x := by
  change u x + v 0 = u x
  rw [map_zero,add_zero]

theorem glue_right (hu : u (1,0) = 1) (hv : v (1,0) = 1) (y : ℝ × F) :
    glue u v (right E y) = v y := by
  change u (y.1,0) + v (0,y.2) = v y
  rw [axis hu,← axis hv y.1,← map_add]
  simp

def body (A : Set (ℝ × E)) (B : Set (ℝ × F)) : Set (ℝ × E × F) :=
  convexHull ℝ ((left F '' A) ∪ (right E '' B))

variable {A U : Set (ℝ × E)} {B V : Set (ℝ × F)}

theorem glue_hull (ha : normFace A U u) (hb : normFace B V v)
    (hu : u (1,0) = 1) (hv : v (1,0) = 1) :
    normFace (body A B) (body U V) (glue u v) := by
  apply normFace.hull
  constructor
  · rintro _ (⟨x,hx,rfl⟩|⟨y,hy,rfl⟩)
    · rw [glue_left]
      exact ha.1 _ hx
    · rw [glue_right hu hv]
      exact hb.1 _ hy
  · rw [ha.2,hb.2]
    ext z
    constructor
    · rintro (⟨x,⟨hx,hx'⟩,rfl⟩|⟨y,⟨hy,hy'⟩,rfl⟩)
      · exact ⟨Or.inl ⟨x,hx,rfl⟩,(glue_left u v x).trans hx'⟩
      · exact ⟨Or.inr ⟨y,hy,rfl⟩,(glue_right hu hv y).trans hy'⟩
    · rintro ⟨⟨x,hx,rfl⟩|⟨y,hy,rfl⟩,he⟩
      · exact Or.inl ⟨x,⟨hx,(glue_left u v x).symm.trans he⟩,rfl⟩
      · exact Or.inr ⟨y,⟨hy,(glue_right hu hv y).symm.trans he⟩,rfl⟩

theorem shared_exposed
    (sa : ∀ x ∈ A, -x ∈ A) (sb : ∀ y ∈ B, -y ∈ B)
    (ea : IsExposed ℝ A U) (eb : IsExposed ℝ B V)
    (pa : ∃ x ∈ A, x ∉ U) (pb : ∃ y ∈ B, y ∉ V)
    (ha : (1,0) ∈ U) (hb : (1,0) ∈ V) :
    IsExposed ℝ (body A B) (body U V) := by
  obtain ⟨u,hu,hu'⟩ := normalize sa ea pa ha
  obtain ⟨v,hv,hv'⟩ := normalize sb eb pb hb
  exact (glue_hull hu hv hu' hv').exposed

omit [TopologicalSpace E] [TopologicalSpace F] in
private theorem direction_const {S : Set E} {a : E} (ha : a ∈ S) (f : E →ₗ[ℝ] F)
    (hc : ∀ x ∈ S, f x = f a) : vectorSpan ℝ S ≤ LinearMap.ker f := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ ha,Submodule.span_le]
  rintro _ ⟨x,hx,rfl⟩
  change f (x-a) = 0
  rw [map_sub,hc x hx,sub_self]

/-- Projection away from the common axis is injective on the entire
direction space of a normalized supporting face through (1,0). -/
theorem axis_free (h : normFace A U u) (ha : (1,0) ∈ U) {x : ℝ × E}
    (hx : x ∈ vectorSpan ℝ U) (hz : x.2 = 0) : x = 0 := by
  have hu : ∀ p ∈ U, u p = 1 := by
    rw [h.2]
    exact fun p hp => hp.2
  have hc := direction_const ha u.toLinearMap (fun p hp => (hu p hp).trans (hu _ ha).symm)
  have he : u x = 0 := hc hx
  have he' : x = (x.1,0) := Prod.ext rfl hz
  rw [he',axis (hu _ ha)] at he
  exact Prod.ext he hz

theorem projected_injective (h : normFace A U u) (ha : (1,0) ∈ U) :
    InjOn Prod.snd (vectorSpan ℝ U : Set (ℝ × E)) := by
  intro x hx y hy he
  exact sub_eq_zero.mp (axis_free h ha ((vectorSpan ℝ U).sub_mem hx hy) (sub_eq_zero.mpr he))

private theorem in_left (ha : (1,0) ∈ U) :
    ((1:ℝ), (0:E), (0:F)) ∈ left F '' U := ⟨(1,0),ha,rfl⟩

private theorem in_right (hb : (1,0) ∈ V) :
    ((1:ℝ), (0:E), (0:F)) ∈ right E '' V := ⟨(1,0),hb,rfl⟩

theorem independent_directions (ha : normFace A U u) (hb : normFace B V v)
    (hu : (1,0) ∈ U) (hv : (1,0) ∈ V) :
    Disjoint (vectorSpan ℝ (left F '' U)) (vectorSpan ℝ (right E '' V)) := by
  have hu' : u (1,0) = 1 := (show (1,0) ∈ {x ∈ A | u x = 1} from ha.2 ▸ hu).2
  have hv' : v (1,0) = 1 := (show (1,0) ∈ {x ∈ B | v x = 1} from hb.2 ▸ hv).2
  have h := glue_hull ha hb hu' hv'
  have inc : left F '' U ⊆ body U V :=
    subset_union_left.trans (subset_convexHull ℝ _)
  have e : ((1:ℝ),(0:E),(0:F)) ∈ body U V := inc (in_left hu)
  let f := (LinearMap.snd ℝ E F).comp (LinearMap.snd ℝ ℝ (E × F))
  let g := (LinearMap.fst ℝ E F).comp (LinearMap.snd ℝ ℝ (E × F))
  have hf := direction_const (in_left (F:=F) hu) f (by rintro _ ⟨_,_,rfl⟩; rfl)
  have hg := direction_const (in_right (E:=E) hv) g (by rintro _ ⟨_,_,rfl⟩; rfl)
  exact Submodule.disjoint_def.mpr fun x hx hy =>
    axis_free h e (vectorSpan_mono ℝ inc hx) (Prod.ext (hg hy) (hf hx))

omit [TopologicalSpace E] [TopologicalSpace F] in
private theorem rank_injective (f : E →ₗ[ℝ] F) (hf : Function.Injective f) (S : Set E) :
    finrank ℝ (vectorSpan ℝ (f '' S)) = finrank ℝ (vectorSpan ℝ S) := by
  have he : (vectorSpan ℝ S).map f = vectorSpan ℝ (f '' S) :=
    AffineMap.map_vectorSpan f.toAffineMap
  rw [← he]
  exact (Submodule.equivMapOfInjective f hf _).finrank_eq.symm

/-- Two proper faces through the positive common vertex have an exposed
convex hull in the larger body and their affine dimensions add. -/
theorem shared_face [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (sa : ∀ x ∈ A, -x ∈ A) (sb : ∀ y ∈ B, -y ∈ B)
    (ea : IsExposed ℝ A U) (eb : IsExposed ℝ B V)
    (pa : ∃ x ∈ A, x ∉ U) (pb : ∃ y ∈ B, y ∉ V)
    (ha : (1,0) ∈ U) (hb : (1,0) ∈ V) :
    IsExposed ℝ (body A B) (body U V) ∧
      InjOn Prod.snd (vectorSpan ℝ (body U V) : Set (ℝ × E × F)) ∧
      finrank ℝ (vectorSpan ℝ (body U V)) =
        finrank ℝ (vectorSpan ℝ U) + finrank ℝ (vectorSpan ℝ V) := by
  obtain ⟨u,hu,hu'⟩ := normalize sa ea pa ha
  obtain ⟨v,hv,hv'⟩ := normalize sb eb pb hb
  have h := glue_hull hu hv hu' hv'
  have e : ((1:ℝ),(0:E),(0:F)) ∈ body U V :=
    subset_convexHull ℝ _ (Or.inl (in_left ha))
  refine ⟨h.exposed,projected_injective h e,?_⟩
  have hd := independent_directions hu hv ha hb
  let l : ℝ × E →ₗ[ℝ] ℝ × E × F := (left F).toLinearMap
  let r : ℝ × F →ₗ[ℝ] ℝ × E × F := (right E).toLinearMap
  have hl : Function.Injective l := by
    exact fun x y he => congrArg (fun z : ℝ × E × F => (z.1,z.2.1)) he
  have hr : Function.Injective r := by
    exact fun x y he => congrArg (fun z : ℝ × E × F => (z.1,z.2.2)) he
  have h₁ := rank_injective l hl U
  have h₂ := rank_injective r hr V
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq
    (vectorSpan ℝ (left F '' U)) (vectorSpan ℝ (right E '' V))
  rw [hd.eq_bot,finrank_bot,add_zero] at h₃
  unfold body
  rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan,
    AffineSubspace.vectorSpan_union_of_mem_of_mem ℝ (in_left ha) (in_right hb),h₃]
  exact congrArg₂ Nat.add h₁ h₂

#print axioms shared_exposed
#print axioms independent_directions
#print axioms shared_face

end WinterPolar

namespace WinterPolar

variable {X E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def corners (p a b : X) : Set X := {p,p+a,p+b,p+a+b}
def panel (p a b c d : X) : Set X := {p+a,p+a+b,p+c,p+c+d}

def obstruction (P : Set X) : Prop :=
  ∃ Q : Set X, Q.Nonempty ∧ IsExposed ℝ P Q ∧
    finrank ℝ (vectorSpan ℝ Q) + 1 = finrank ℝ (vectorSpan ℝ P) ∧
    ∃ f : X →L[ℝ] ℝ, ∃ x ∈ P, ∃ y ∈ P, ∀ z ∈ Q, f x < f z ∧ f z < f y

omit [NormedSpace ℝ X] in
private theorem split_corners (p a b c d : X) :
    corners p a b ∪ corners p c d = panel p a b c d ∪ {p,p+b,p+d} := by
  ext z
  simp only [corners,panel,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

private theorem corner_span (p a b c d : X) :
    vectorSpan ℝ (corners p a b ∪ corners p c d) =
    vectorSpan ℝ (panel p a b c d) ⊔ Submodule.span ℝ {a} := by
  let S := panel p a b c d
  let M := vectorSpan ℝ S
  let W := M ⊔ Submodule.span ℝ {a}
  have ha : p+a ∈ S := by simp [S,panel]
  have hM : M ≤ W := le_sup_left
  have hW : a ∈ W := (show Submodule.span ℝ {a} ≤ W from le_sup_right)
    (Submodule.subset_span rfl)
  have diff : ∀ x ∈ S, ∀ y ∈ S, x-y ∈ W :=
    fun _ hx _ hy => hM (vsub_mem_vectorSpan ℝ hx hy)
  rw [split_corners]
  apply le_antisymm
  · rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_union_left _ ha),Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    change x-(p+a) ∈ W
    rcases hx with h|h
    · exact diff x h _ ha
    simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with h|h|h <;> rw [h]
    · rw [show p-(p+a) = -a by abel]
      exact W.neg_mem hW
    · rw [show p+b-(p+a) = (p+a+b-(p+a))-a by abel]
      exact W.sub_mem (diff _ (by simp [S,panel]) _ ha) hW
    · rw [show p+d-(p+a) = (p+c+d-(p+c))-a by abel]
      exact W.sub_mem (diff _ (by simp [S,panel]) _ (by simp [S,panel])) hW
  · refine sup_le (vectorSpan_mono ℝ subset_union_left)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    have he := vsub_mem_vectorSpan ℝ
      (show p+a ∈ panel p a b c d ∪ {p,p+b,p+d} from Or.inl ha)
      (show p ∈ panel p a b c d ∪ {p,p+b,p+d} by simp)
    simpa [vsub_eq_sub] using he

/-- A certificate for the C4 obstruction. The displayed four corner points
span an exposed facet. The other objective strictly brackets its whole range. -/
theorem rectangle_certificate [FiniteDimensional ℝ X]
    {p a b c d : X} (g f : X →L[ℝ] ℝ)
    (gp : g p = 0) (ga : g a = 1) (gb : g b = 0) (gc : g c = 1) (gd : g d = 0)
    (fp : f p = 0) (fa : f a = -1) (fb : f b = 2) (fc : f c = 1) (fd : f d = -2) :
    obstruction (convexHull ℝ (corners p a b ∪ corners p c d)) := by
  let S := panel p a b c d
  let T := corners p a b ∪ corners p c d
  have he : T = S ∪ {p,p+b,p+d} := split_corners p a b c d
  have hn : p+a ∈ S := by simp [S,panel]
  have h1 : ∀ z ∈ S, g z = 1 := by
    simp [S,panel,gp,ga,gb,gc,gd]
  have h0 : ∀ z ∈ ({p,p+b,p+d} : Set X), g z = 0 := by simp [gp,gb,gd]
  have hg : normFace T S g := by
    rw [he]
    refine ⟨?_,?_⟩
    · rintro z (hz|hz)
      · exact (h1 _ hz).le
      · rw [h0 _ hz]; exact zero_le_one
    · ext z
      constructor
      · exact fun hz => ⟨Or.inl hz,h1 _ hz⟩
      · rintro ⟨hz|hz,hz'⟩
        · exact hz
        · exact (zero_ne_one ((h0 _ hz).symm.trans hz')).elim
  have hnot : a ∉ vectorSpan ℝ S := by
    intro ha
    have hh := direction_const hn g.toLinearMap
      (fun z hz => (h1 z hz).trans (h1 _ hn).symm)
    exact one_ne_zero (ga.symm.trans (hh ha))
  refine ⟨convexHull ℝ S,⟨p+a,subset_convexHull ℝ _ hn⟩,hg.hull.exposed,?_,f,
    p+d,subset_convexHull ℝ _ (Or.inr (by simp [corners])),
    p+b,subset_convexHull ℝ _ (Or.inl (by simp [corners])),?_⟩
  · rw [← direction_affineSpan, ← direction_affineSpan ℝ (convexHull ℝ T),
      affineSpan_convexHull,affineSpan_convexHull]
    rw [direction_affineSpan,direction_affineSpan,corner_span]
    exact (Submodule.finrank_sup_span_singleton hnot).symm
  · have hl : S ⊆ {z | f (p+d) < f z} := by
      norm_num [Set.subset_def,S,panel,fp,fa,fb,fc,fd]
    have hu : S ⊆ {z | f z < f (p+b)} := by
      norm_num [Set.subset_def,S,panel,fp,fa,fb,fc,fd]
    exact fun _ hz => ⟨convexHull_min hl (convex_halfSpace_gt f.toLinearMap.isLinear _) hz,
      convexHull_min hu (convex_halfSpace_lt f.toLinearMap.isLinear _) hz⟩

#print axioms rectangle_certificate

def square (e : Bool → ℝ × E) : Set (ℝ × E) :=
  convexHull ℝ (corners (1,0) (e false) (e true))

private theorem anchor (e : Bool → ℝ × E) : (1,0) ∈ square e :=
  subset_convexHull ℝ _ (by simp [corners])

private theorem prescribe [FiniteDimensional ℝ E]
    {A : Set (ℝ × E)} {e : Bool → ℝ × E}
    {u : ℝ × E →L[ℝ] ℝ} (h : normFace A (square e) u)
    (he : LinearIndependent ℝ e) (r s : ℝ) :
    ∃ l : E →L[ℝ] ℝ, l (e false).2 = r ∧ l (e true).2 = s := by
  let pr := LinearMap.snd ℝ ℝ E
  have inc : Submodule.span ℝ (range e) ≤ vectorSpan ℝ (square e) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hh : (1,0) + e i ∈ square e :=
      subset_convexHull ℝ _ (by cases i <;> simp [corners])
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hh (anchor e)
  have hinj : InjOn pr (Submodule.span ℝ (range e) : Set (ℝ × E)) :=
    (projected_injective h (anchor e)).mono inc
  have hi := he.map_injOn pr hinj
  let B := Basis.span hi
  let vals : Bool → ℝ := fun i => if i then s else r
  obtain ⟨l,hl⟩ := (B.constr ℝ vals).exists_extend
  have hv (i : Bool) : l (e i).2 = vals i := by
    have hi' := (LinearMap.congr_fun hl (B i)).trans (B.constr_basis ℝ vals i)
    unfold B at hi'
    rw [Basis.span_apply] at hi'
    exact hi'
  exact ⟨l.toContinuousLinearMap,hv false,hv true⟩

private theorem corners_image (f : X →L[ℝ] E) (p a b : X) :
    f '' convexHull ℝ (corners p a b) = convexHull ℝ (corners (f p) (f a) (f b)) := by
  change f.toLinearMap '' _ = _
  rw [LinearMap.image_convexHull]
  simp [corners,image_insert_eq]

theorem squares_hull (e : Bool → ℝ × E) (d : Bool → ℝ × F) :
    body (square e) (square d) =
    convexHull ℝ (corners (1,0,0) (left F (e false)) (left F (e true)) ∪
      corners (1,0,0) (right E (d false)) (right E (d true))) := by
  unfold body square
  rw [corners_image,corners_image,convexHull_convexHull_union_left,
    convexHull_convexHull_union_right]
  rfl

private def joint (f : E →L[ℝ] ℝ) (g : F →L[ℝ] ℝ) : ℝ × E × F →L[ℝ] ℝ :=
  (f.coprod g).comp (ContinuousLinearMap.snd ℝ ℝ (E × F))

private theorem jointL (f : E →L[ℝ] ℝ) (g : F →L[ℝ] ℝ) (x : ℝ × E) :
    joint f g (left F x) = f x.2 := by
  change f x.2 + g 0 = f x.2
  rw [map_zero,add_zero]

private theorem jointR (f : E →L[ℝ] ℝ) (g : F →L[ℝ] ℝ) (x : ℝ × F) :
    joint f g (right E x) = g x.2 := by
  change f 0 + g x.2 = g x.2
  rw [map_zero,zero_add]

private theorem joint0 (f : E →L[ℝ] ℝ) (g : F →L[ℝ] ℝ) :
    joint f g (1,0,0) = 0 := by
  change f 0 + g 0 = 0
  rw [map_zero,map_zero,zero_add]

/-- Two proper parallelogram faces at the shared positive vertex force an
exposed face that violates the extremal-pair condition on one of its facets. -/
theorem shared_squares [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {A : Set (ℝ × E)} {B : Set (ℝ × F)}
    {e : Bool → ℝ × E} {d : Bool → ℝ × F}
    (sa : ∀ x ∈ A, -x ∈ A) (sb : ∀ y ∈ B, -y ∈ B)
    (ea : IsExposed ℝ A (square e)) (eb : IsExposed ℝ B (square d))
    (pa : ∃ x ∈ A, x ∉ square e) (pb : ∃ y ∈ B, y ∉ square d)
    (he : LinearIndependent ℝ e) (hd : LinearIndependent ℝ d) :
    IsExposed ℝ (body A B) (body (square e) (square d)) ∧
    obstruction (body (square e) (square d)) := by
  obtain ⟨u,hu,hu'⟩ := normalize sa ea pa (anchor e)
  obtain ⟨v,hv,hv'⟩ := normalize sb eb pb (anchor d)
  refine ⟨(glue_hull hu hv hu' hv').exposed,?_⟩
  obtain ⟨l,la,lb⟩ := prescribe hu he 1 0
  obtain ⟨r,rc,rd⟩ := prescribe hv hd 1 0
  obtain ⟨l',la',lb'⟩ := prescribe hu he (-1) 2
  obtain ⟨r',rc',rd'⟩ := prescribe hv hd 1 (-2)
  rw [squares_hull]
  exact rectangle_certificate (joint l r) (joint l' r')
    (joint0 _ _) ((jointL _ _ _).trans la) ((jointL _ _ _).trans lb)
    ((jointR _ _ _).trans rc) ((jointR _ _ _).trans rd)
    (joint0 _ _) ((jointL _ _ _).trans la') ((jointL _ _ _).trans lb')
    ((jointR _ _ _).trans rc') ((jointR _ _ _).trans rd')

#print axioms shared_squares
end WinterPolar

