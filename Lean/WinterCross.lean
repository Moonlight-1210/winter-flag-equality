import WinterEvaluation

/-!
Realizing the two-block obstruction in an actual join. We derive a pair of
test effects in the second block from a non-pyramid condition. A homogeneous
coordinate detecting just one vertex would split it off as a point factor.
-/
noncomputable section
open scoped Classical
namespace WinterBlocks

section
variable {E J : Type*} [AddCommGroup E] [Module ℝ E]

/-- Rank-one restriction kernel for a normalized supporting functional. -/
def FacetForm (B : Set E) (a : E →ₗ[ℝ] ℝ) : Prop :=
  (∃ x ∈ B, a x = 1) ∧ (∀ x ∈ B, a x = 0 ∨ a x = 1) ∧
  ∀ g : E →ₗ[ℝ] ℝ, (∀ x ∈ B, a x = 0 → g x = 0) →
    ∃ r : ℝ, ∀ x ∈ B, g x = r * a x

/-- No vertex can be split off as a join summand. -/
def NoApex (B : Set E) : Prop :=
  ∀ q ∈ B, ∀ a : E →ₗ[ℝ] ℝ, a q = 1 → ∃ y ∈ B, y ≠ q ∧ a y ≠ 0

namespace Presentation
variable {B : Set E} {f : J → E →ₗ[ℝ] ℝ} {one : J}
  (H : Presentation B f one)
  (bin : ∀ j, ∀ x ∈ B, f j x = 0 ∨ f j x = 1)

include H in
theorem mass {q : E} (hq : q ∈ B) : f one q = 1 :=
  ((H.hull q).mp (subset_convexHull ℝ B hq)).1

include H bin

/-- Given a supporting zero set and a generator outside it, some displayed
inequality contains that zero set and still misses the chosen generator.
This works for an arbitrary index type J. -/
theorem refine_zero {q : E} (hq : q ∈ B) (g : E →ₗ[ℝ] ℝ)
    (hn : ∀ x ∈ B, 0 ≤ g x) (hp : 0 < g q) :
    ∃ j, f j q = 1 ∧ ∀ x ∈ B, g x = 0 → f j x = 0 := by
  by_contra! bad
  let Z := H.finite.toFinset.filter (fun x => g x = 0)
  have mem {x : E} : x ∈ Z ↔ x ∈ B ∧ g x = 0 := by simp [Z]
  obtain ⟨y,hy,hy0,_⟩ := bad one (H.mass hq)
  have hc : (1 : ℝ) ≤ Z.card :=
    Nat.one_le_cast.mpr (Finset.one_le_card.mpr ⟨y,mem.mpr ⟨hy,hy0⟩⟩)
  let m : ℝ := 2 * Z.card - 1
  have hm : 0 < m := by unfold m; linarith
  let r := (2 : ℝ) • ∑ x ∈ Z, x
  have hr (u : E →ₗ[ℝ] ℝ) : u r = 2 * ∑ x ∈ Z, u x := by simp [r]
  have rn (j : J) : 0 ≤ f j r - f j q := by
    rw [hr]
    have lo (x : E) (hx : x ∈ Z) : 0 ≤ f j x := by
      rcases bin j x (mem.mp hx).1 with h | h <;> linarith
    rcases bin j q hq with h | h
    · linarith [Finset.sum_nonneg lo]
    obtain ⟨x,hx,hz,hnz⟩ := bad j h
    have he := (bin j x hx).resolve_left hnz
    linarith [Finset.single_le_sum lo (mem.mpr ⟨hx,hz⟩)]
  have rm : f one r - f one q = m := by
    rw [hr,H.mass hq,Finset.sum_congr rfl (fun x hx => H.mass (mem.mp hx).1)]
    simp [m]
  have hr0 : g r = 0 := by
    rw [hr,Finset.sum_eq_zero (fun _ hx => (mem.mp hx).2),mul_zero]
  have hk : m⁻¹ • (r-q) ∈ convexHull ℝ B := by
    apply (H.hull _).mpr
    constructor
    · rw [map_smul,smul_eq_mul,map_sub,rm,inv_mul_cancel₀ hm.ne']
    intro j
    rw [map_smul,smul_eq_mul,map_sub]
    exact mul_nonneg (inv_pos.mpr hm).le (rn j)
  have hv : convexHull ℝ B ⊆ {x | 0 ≤ g x} :=
    convexHull_min hn (convex_halfSpace_ge g.isLinear 0)
  have h : 0 ≤ g (m⁻¹ • (r-q)) := hv hk
  rw [map_smul,smul_eq_mul,map_sub,hr0] at h
  exact (mul_neg_of_pos_of_neg (inv_pos.mpr hm) (by linarith : 0 - g q < 0)).not_ge h

/-- Minimal support among the displayed inequalities positive at q yields
a genuine facet form. One may prescribe additional zeros with the form g. -/
theorem refine_facet {q : E} (hq : q ∈ B) (g : E →ₗ[ℝ] ℝ)
    (hn : ∀ x ∈ B, 0 ≤ g x) (hp : 0 < g q) :
    ∃ j, f j q = 1 ∧ (∀ x ∈ B, g x = 0 → f j x = 0) ∧ FacetForm B (f j) := by
  let S (j : J) := H.finite.toFinset.filter (fun x => f j x = 1)
  have mem {x : E} {j : J} : x ∈ S j ↔ x ∈ B ∧ f j x = 1 := by simp [S]
  let R (j : J) := f j q = 1 ∧ ∀ x ∈ B, g x = 0 → f j x = 0
  obtain ⟨k,hk⟩ := H.refine_zero bin hq g hn hp
  have ex : ∃ n, ∃ j, R j ∧ (S j).card = n := ⟨_,k,hk,rfl⟩
  obtain ⟨j,⟨jq,jz⟩,hmin⟩ := Nat.find_spec ex
  refine ⟨j,jq,jz,⟨q,hq,jq⟩,bin j,?_⟩
  intro u hu
  have low (w : E →ₗ[ℝ] ℝ) (hw : ∀ x ∈ B, f j x = 0 → w x = 0) :
      ∀ x ∈ S j, w q ≤ w x := by
    obtain ⟨y,hy,hle⟩ := (S j).exists_min_image w ⟨q,mem.mpr ⟨hq,jq⟩⟩
    have hy' := mem.mp hy
    let v := w - w y • f j
    have van (x : E) (hx : x ∈ B) (hz : f j x = 0) : v x = 0 := by
      simp [v,hz,hw x hx hz]
    have nn (x : E) (hx : x ∈ B) : 0 ≤ v x := by
      rcases bin j x hx with h | h
      · exact (van x hx h).ge
      simpa [v,h] using sub_nonneg.mpr (hle x (mem.mpr ⟨hx,h⟩))
    suffices hh : w q ≤ w y from fun x hx => hh.trans (hle x hx)
    by_contra! hlt
    have pos : 0 < v q := by simpa [v,jq] using sub_pos.mpr hlt
    obtain ⟨l,hlq,hl⟩ := H.refine_zero bin hq v nn pos
    have hl' (x : E) (hx : x ∈ B) (hz : f j x = 0) := hl x hx (van x hx hz)
    have hlr : R l := ⟨hlq,fun x hx hz => hl' x hx (jz x hx hz)⟩
    have hs : S l ⊂ S j := by
      constructor
      · intro x hx
        obtain ⟨hx',he⟩ := mem.mp hx
        exact mem.mpr ⟨hx',(bin j x hx').resolve_left (fun h => by
          have h0 := hl' x hx' h
          linarith)⟩
      intro hs
      have he := (mem.mp (hs hy)).2
      have hz := hl y hy'.1 (by simp [v,hy'.2])
      linarith
    have hh : Nat.find ex ≤ (S l).card := Nat.find_min' ex ⟨l,hlr,rfl⟩
    exact (Finset.card_lt_card hs).not_ge (hmin ▸ hh)
  refine ⟨u q,?_⟩
  intro x hx
  rcases bin j x hx with h | h
  · simp [hu x hx h,h]
  have hm : x ∈ S j := mem.mpr ⟨hx,h⟩
  have a := low u hu x hm
  have b := low (-u) (fun x hx hz => by simp [hu x hx hz]) x hm
  simpa [h] using le_antisymm (show u x ≤ u q by simpa using b) a

theorem right_tests (ha : NoApex B) {q : E} (hq : q ∈ B) :
    ∃ (b d : E →ₗ[ℝ] ℝ), FacetForm B b ∧ b q = 1 ∧ d q = 0 ∧
      (∀ x ∈ B, d x = 0 ∨ d x = 1) ∧ ∃ y ∈ B, b y = 1 ∧ d y = 1 := by
  obtain ⟨j,hj,_,hf⟩ := H.refine_facet bin hq (f one)
    (by intro x hx; rw [H.mass hx]; norm_num) (by rw [H.mass hq]; norm_num)
  obtain ⟨y,hy,hyq,hb⟩ := ha q hq (f j) hj
  have hy' := (bin j y hy).resolve_left hb
  obtain ⟨l,hl⟩ := not_forall.mp (fun h => hyq (H.separates h))
  rcases bin l q hq with hq' | hq'
  · have hyl := (bin l y hy).resolve_left (fun h => hl (h.trans hq'.symm))
    exact ⟨f j,f l,hf,hj,hq',bin l,y,hy,hy',hyl⟩
  have hyl := (bin l y hy).resolve_right (fun h => hl (h.trans hq'.symm))
  refine ⟨f j,f one - f l,hf,hj,by simp [H.mass hq,hq'],?_,y,hy,hy',by simp [H.mass hy,hyl]⟩
  intro x hx
  rcases bin l x hx with h | h <;> simp [H.mass hx,h]

end Presentation
end

section
variable {E D X : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup D] [Module ℝ D]

/-- Affine evaluations on the two bottom parts in homogeneous coordinates,
and on the top at height one. -/
def Joined (B : Set E) (C : Set D) (u : X → E) (v : X → D)
    (g : Eval B C X) : Prop :=
  ∃ (l : E →ₗ[ℝ] ℝ) (r : D →ₗ[ℝ] ℝ) (t : ℝ),
    (∀ x, g.left x = l x) ∧ (∀ y, g.right y = r y) ∧
    ∀ z, g.top z = l (u z) + r (v z) + t
end

namespace Data.Witness
variable {X I J : Type*} {M : Data X I J} {atom : I → J → Prop}
    (W : M.Witness atom)

/-- The fixed difference in the second block has mass one. This is not a
field of Witness. A mass-zero fixed difference would annihilate every effect
by the complement identity, contradicting variation of the block. -/
theorem second_mass (hv : M.Vary) {x y : X} (hx : W.side x) (hy : ¬W.side y) :
    M.mass y W.p - M.mass x W.p = 1 := by
  obtain ⟨m,hm,he⟩ := W.fixed M.one
  rw [mass,mass,he x y hx hy]
  rcases hm with h0 | h1
  · have eq (a b : X) (ha : W.side a) (hb : ¬W.side b) :
        M.v a W.p = M.v b W.p := by
      funext j
      obtain ⟨l,hl⟩ := M.complement W.p j
      obtain ⟨q,hq,hq'⟩ := W.fixed j
      obtain ⟨r,hr,hr'⟩ := W.fixed l
      rcases hq with h | h <;> rcases hr with h' | h' <;>
        linarith [hl b a,hq' a b ha hb,hr' a b ha hb,he a b ha hb]
    have flat (z : X) : M.v z W.p = M.v x W.p := by
      by_cases hz : W.side z
      · exact (eq z y hz hy).trans (eq x y hx hy).symm
      exact (eq x z hx hz).symm
    obtain ⟨a,b,hab⟩ := hv W.p
    exact (hab ((flat a).trans (flat b).symm)).elim
  exact h1

theorem first_mass (hv : M.Vary) {x y : X} (hx : W.side x) (hy : ¬W.side y) :
    M.mass x W.i - M.mass y W.i = 1 := by
  have hs := W.second_mass hv hx hy
  have ne : M.mass y ≠ M.mass x := by intro h; rw [h,sub_self] at hs; linarith
  obtain ⟨i,k,hik,h⟩ := M.root ne
  have hi : i = W.p := by
    by_contra hn
    have hp := h W.p
    simp only [e,if_neg (Ne.symm hn)] at hp
    split at hp <;> linarith
  have hk : k = W.i := (W.covers k).resolve_right (fun e' => hik (hi.trans e'.symm))
  have h' := h W.i
  rw [hi,hk] at h'
  simp [e,W.distinct] at h'
  linarith

variable {E : I → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {B : ∀ i, Set (E i)} {f : ∀ i, J → E i →ₗ[ℝ] ℝ}
    {p : X → ∀ i, E i}
    (H : ∀ i, Presentation (B i) (f i) M.one)
    (coord : ∀ x i j, M.v x i j = f i j (p x i))

include H coord

/-- One genuine vertex of the second block realizes every cross difference. -/
theorem fixed_vertex (hv : M.Vary) :
    ∃ q ∈ B W.p, q ∈ (convexHull ℝ (B W.p)).extremePoints ℝ ∧
      ∀ x y, W.side x → ¬W.side y → p y W.p - p x W.p = q := by
  obtain ⟨x,_,hx,_⟩ := W.firstVar
  obtain ⟨y,_,hy,_⟩ := W.secondVar
  obtain ⟨hq,he⟩ := unit_difference H coord (W.second_mass hv hx hy)
  refine ⟨_,hq,he,?_⟩
  intro a b ha hb
  apply (H W.p).separates
  intro j
  obtain ⟨r,_,hr⟩ := W.fixed j
  simp only [map_sub,← coord,hr a b ha hb,hr x y hx hy]

omit H coord in
private theorem constant_of_cross (u v : X → ℝ)
    (h : ∀ x y, W.side x → ¬W.side y → u x - u y = v x - v y) :
    ∃ c : ℝ, ∀ x, u x = v x + c := by
  obtain ⟨x,_,hx,_⟩ := W.firstVar
  obtain ⟨y,_,hy,_⟩ := W.secondVar
  refine ⟨u x - v x,?_⟩
  intro a
  by_cases ha : W.side a
  · linarith [h x y hx hy,h a y ha hy]
  linarith [h x a hx ha]

/-- Construct all four restriction and generation tests of Cross from the
two actual blocks. No ambient spanning condition on the chosen generators
is needed, because every cross difference lands on a generator. -/
theorem build_cross (hv : M.Vary)
    (hf : FacetForm (B W.i) (f W.i W.j))
    (hb : ∀ j, ∀ x ∈ B W.p, f W.p j x = 0 ∨ f W.p j x = 1)
    (ha : NoApex (B W.p)) :
    ∃ G : W.Cross (B W.i) (B W.p),
      G.S = Joined (B W.i) (B W.p) (fun x => p x W.i) (fun x => p x W.p) := by
  obtain ⟨q,hq,_,fixed⟩ := W.fixed_vertex H coord hv
  obtain ⟨b,d,fb,bq,dq,bd,y,hy,by',dy⟩ := (H W.p).right_tests hb ha hq
  let a := f W.i W.j
  have hU (x : X) : W.U x = a (p x W.i) - W.z := by simp [U,a,coord]
  have hV (x y : X) (hx : W.side x) (hy : ¬W.side y) :
      W.V x = 0 ∧ W.V y = 1 := by simp [V,hx,hy]
  obtain ⟨z,hz,hz'⟩ := hf.1
  refine ⟨⟨Joined _ _ (fun x => p x W.i) (fun x => p x W.p),
      fun z => a z,fun z => b z,fun z => d z,
      fun z => hf.2.1 z z.property,fun z => fb.2.1 z z.property,fun z => bd z z.property,
      ⟨⟨z,hz⟩,hz'⟩,⟨⟨y,hy⟩,by',dy⟩,?_,?_,?_,?_⟩,rfl⟩
  · intro r s t u
    let l := r • a
    let n := s • b + t • d
    have en : n q = s := by simp [n,bq,dq]
    obtain ⟨c,hc⟩ := W.constant_of_cross
      (fun x => r * W.U x + s * W.V x + u)
      (fun x => l (p x W.i) + n (p x W.p)) (by
        intro x y hx hy
        have hn : n (p y W.p) - n (p x W.p) = s := by
          rw [← map_sub,fixed x y hx hy,en]
        rw [hU,hU,(hV x y hx hy).1,(hV x y hx hy).2]
        simp only [l,LinearMap.smul_apply,smul_eq_mul]
        linarith)
    exact ⟨l,n,c,by intro x; simp [l],by intro x; simp [n],hc⟩
  · rintro g ⟨l,_,_,hl,_⟩ h
    obtain ⟨r,hr⟩ := hf.2.2 l (fun x hx hx' => (hl ⟨x,hx⟩).symm.trans (h ⟨x,hx⟩ hx'))
    exact ⟨r,fun x => (hl x).trans (hr x x.property)⟩
  · rintro g ⟨_,n,_,_,hn,_⟩ h
    obtain ⟨r,hr⟩ := fb.2.2 n (fun x hx hx' => (hn ⟨x,hx⟩).symm.trans (h ⟨x,hx⟩ hx'))
    exact ⟨r,fun x => (hn x).trans (hr x x.property)⟩
  rintro g ⟨l,n,t,hl,hn,ht⟩ r s hgl hgn
  apply W.constant_of_cross g.top (fun x => r * W.U x + s * W.V x)
  intro x y hx hy
  have hp := (unit_difference H coord (W.first_mass hv hx hy)).1
  have ll : l (p x W.i - p y W.i) = r * a (p x W.i - p y W.i) :=
    (hl ⟨_,hp⟩).symm.trans (hgl ⟨_,hp⟩)
  have nn : n (p y W.p) - n (p x W.p) = s := by
    rw [← map_sub,fixed x y hx hy]
    have h : n q = s * b q := (hn ⟨_,hq⟩).symm.trans (hgn ⟨_,hq⟩)
    rwa [bq,mul_one] at h
  rw [map_sub,map_sub] at ll
  rw [ht,ht,hU,hU,(hV x y hx hy).1,(hV x y hx hy).2]
  linarith

end Data.Witness

#print axioms Presentation.refine_facet
#print axioms Presentation.right_tests
#print axioms Data.Witness.fixed_vertex
#print axioms Data.Witness.build_cross
end WinterBlocks
