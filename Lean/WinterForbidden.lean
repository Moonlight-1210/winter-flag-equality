import WinterRowPair
import WinterEffectExtreme
import WinterClassification

/-! A recognition theorem using two rows of the whole slack matrix
and one facet of a face. The offending rows need not be sought among
all binary affine functions. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {Q F : Finset L}

/-- Two rows both read 11 at x and 00 at y, but 11 never occurs on F.
The two columns x,y lie in the opposite level of the same face Q. -/
def Forbidden (A : Cloud L) : Prop :=
  ∃ (Q F : Finset L) (x y : L) (r s : Func L),
    A.Ex Q A.P ∧ A.MaxFace F Q ∧ x ∈ Q ∧ x ∉ F ∧ y ∈ Q ∧ y ∉ F ∧
    A.Rises A.P x y r ∧ A.Rises A.P x y s ∧ ∀ z ∈ F, r z + s z ≤ 1

theorem TwoLevel.lift_bit (ht : A.TwoLevel A.P) (hn : ¬ A.Forbidden)
    (hq : A.Ex Q A.P) (h : A.MaxFace F Q)
    (u : Func L) (hu : u ∈ A.V) (hb : ∀ z ∈ F, u z = 0 ∨ u z = 1) :
    ∃ v ∈ A.V, Effect Q v ∧ ∀ z ∈ F, v z = u z := by
  obtain ⟨y,hy,hmin⟩ := (Q \ F).exists_min_image u (Finset.sdiff_nonempty.mpr h.2.1.2)
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨g,hg,h0,h1⟩ := ht.face hq h
  let v := u - u y • g
  have he (z) (hz : z ∈ F) : v z = u z := by simp [v,h0 z hz]
  refine ⟨v,A.V.sub_mem hu (A.V.smul_mem _ hg),?_,he⟩
  intro z hz
  by_cases hf : z ∈ F
  · rw [he z hf]
    rcases hb z hf with h'|h' <;> simp [h']
  have hvz : v z = u z - u y := by simp [v,h1 z hz hf]
  rw [hvz]
  refine ⟨sub_nonneg.mpr (hmin _ (Finset.mem_sdiff.mpr ⟨hz,hf⟩)),?_⟩
  by_contra! hd
  obtain ⟨r,hr,_,hp⟩ := ht.extract hq h hz hf hy hyf u hu hb (by linarith)
  obtain ⟨s,hs,hpair⟩ := hp hd
  refine hn ⟨Q,F,z,y,r,s,hq,h,hz,hf,hy,hyf,hr,hs,fun k hk => (hpair k hk).trans ?_⟩
  rcases hb k hk with h'|h' <;> simp [h']

theorem TwoLevel.no_bad_step (ht : A.TwoLevel A.P) (hn : ¬ A.Forbidden)
    {Q F : Finset L} (hr : A.Reached Q) (h : A.MaxFace F Q) :
    A.CanLift F Q := by
  have hp := h.1.2.1.mono (Finset.Subset.trans h.1.1 (A.inside hr))
  have hq := (reached_iff_ex hp).mp hr
  apply canLift_of_binary h hr _ (ht.lift_bit hn hq h)
  intro G T he hg
  have htr := reached_of_ex (.step hr h) he
  exact cover_of_lift hg (TwoLevel.no_bad_step ht hn htr hg)
termination_by Q.card
decreasing_by
  exact lt_of_le_of_lt (Finset.card_le_card he.1) (Finset.card_lt_card h.2.1)

/-- An explicit witness attains local centered extension cost exactly two.
The lower bound applies to every representative, including on the whole body. -/
theorem Forbidden.witness (hb : A.Forbidden) (ht : A.TwoLevel A.P) :
    ∃ (Q F : Finset L) (x y : L) (u : Func L),
      A.Ex Q A.P ∧ A.MaxFace F Q ∧ x ∈ Q ∧ y ∈ Q ∧ u ∈ A.V ∧
      (∀ z ∈ F, |u z| ≤ 1) ∧ (∀ z ∈ Q, |u z| ≤ 2) ∧
      ∀ v ∈ A.V, (∀ z ∈ F, v z = u z) → v x - v y = 4 := by
  obtain ⟨Q,F,x,y,r,s,hq,h,hx,hxf,hy,hyf,⟨hr,hrx,hry⟩,⟨hs,hsx,hsy⟩,hl⟩ := hb
  obtain ⟨g,hg,h0,h1⟩ := ht.face hq h
  let u := (2:ℝ) • (r + s) - (1 : Func L) - g
  have hu : u ∈ A.V :=
    A.V.sub_mem (A.V.sub_mem (A.V.smul_mem _ (A.V.add_mem hr.1 hs.1)) A.unit) hg
  have val (z) : u z = 2 * (r z + s z) - 1 - g z := rfl
  have small (z) (hz : z ∈ F) : |u z| ≤ 1 := by
    rw [val,h0 z hz,abs_le]
    have hk := hq.1 (h.1.1 hz)
    constructor <;> linarith [(hr.effect z hk).1,(hs.effect z hk).1,hl z hz]
  refine ⟨Q,F,x,y,u,hq,h,hx,hy,hu,small,?_,?_⟩
  · intro z hz
    by_cases hf : z ∈ F
    · exact (small z hf).trans (by norm_num)
    rw [val,h1 z hz hf,abs_le]
    obtain ⟨a,b⟩ := hr.effect z (hq.1 hz)
    obtain ⟨c,d⟩ := hs.effect z (hq.1 hz)
    constructor <;> linarith
  intro v hv he
  rw [(ht.face hq).equal_diff h hx hxf hy hyf hv hu he,val,val,hrx,hry,hsx,hsy,
    h1 x hx hxf,h1 y hy hyf]
  norm_num

theorem TwoLevel.cover_iff (ht : A.TwoLevel A.P) :
    A.model.Cover ↔ ¬ A.Forbidden := by
  refine ⟨fun hc hb => ?_,fun hn => (Cloud.cover_iff A).mpr (ht.no_bad_step hn)⟩
  obtain ⟨Q,F,x,y,u,hq,h,hx,hy,hu,hsmall,hlarge,hgap⟩ := hb.witness ht
  have hd := hgap u hu (fun _ _ => rfl)
  obtain ⟨z,hz,hz'⟩ := hc (show A.model.facet F Q from ⟨reached_of_ex .root hq,h⟩)
    u hu y hy x hx
  obtain ⟨a,b⟩ := abs_le.mp (hlarge x hx)
  obtain ⟨c,d⟩ := abs_le.mp (hlarge y hy)
  have hbd := abs_le.mp (hsmall z hz)
  rcases hz' with h'|h' <;> linarith

#print axioms TwoLevel.no_bad_step
#print axioms Forbidden.witness
#print axioms TwoLevel.cover_iff
end Winter.Cloud

namespace Winter.Cloud
variable {L : Type*} {A : Cloud L}

theorem twoLevel_of_cover (hc : A.model.Cover) : A.TwoLevel A.P := by
  intro F h
  obtain ⟨m,hm,hval⟩ := two_levels hc .root h
  refine ⟨m⁻¹ • A.slack F A.P,A.V.smul_mem _ (A.sl h).1,?_,?_⟩
  · intro z hz
    simp [(A.sl h).2.1 z hz]
  intro z hz hn
  simp [hval z hz hn,hm.ne']

theorem cover_iff_rows (A : Cloud L) :
    A.model.Cover ↔ A.TwoLevel A.P ∧ ¬ A.Forbidden :=
  ⟨fun hc => ⟨twoLevel_of_cover hc,(twoLevel_of_cover hc).cover_iff.mp hc⟩,
    fun h => h.1.cover_iff.mpr h.2⟩

#print axioms cover_iff_rows
end Winter.Cloud

namespace Winter
open Set
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset E}

/-- The affine classification can be tested on the binary slack matrix
once two-levelness has been checked. -/
theorem hannerFace_iff_rows (hn : S.Nonempty) :
    HannerFace (convexHull ℝ (S : Set E)) ↔
      (polytope S).TwoLevel (vertices S) ∧ ¬ (polytope S).Forbidden := by
  rw [← extension_iff_hannerFace ⟨S,rfl⟩ ((Finset.coe_nonempty.mpr hn).convexHull (𝕜 := ℝ)),
      ← cover_iff_extendsEffects]
  exact Cloud.cover_iff_rows _

end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {S : Finset E}

theorem flag_equality_iff_rows (hs : affineSpan ℝ (S : Set E) = ⊤) :
    W (convexHull ℝ (S : Set E)) = allFlagCount (convexHull ℝ (S : Set E)) ↔
      (polytope S).TwoLevel (vertices S) ∧ ¬ (polytope S).Forbidden := by
  rw [all_flag_equality_iff hs,← cover_iff_extendsEffects]
  exact Cloud.cover_iff_rows _

end
#print axioms hannerFace_iff_rows
#print axioms flag_equality_iff_rows
end Winter
