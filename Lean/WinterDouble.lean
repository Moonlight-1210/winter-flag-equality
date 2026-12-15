import WinterJoin
import WinterEvaluation

/-!
Uniform elimination of the exceptional two-block configuration. Only
extension from exposed subsets and the block effects are used. This works
even when the second block consists of just one point.
-/
noncomputable section
open scoped Classical
open AffineExtension WinterBlocks
namespace Winter.Cloud
variable {L I J : Type*} {A : Cloud L} {F E : Finset L}

/-- The cloud's one-step extension theorem applies to every exposed subset,
via successively larger containing facets. -/
theorem extend_exposed {E : Finset L} (hc : A.model.Cover) (hr : A.Reached E) (hf : A.Ex F E)
    {u : Func L} (hu : u ∈ A.V) (hb : Effect F u) :
    ∃ v ∈ A.V, Effect E v ∧ ∀ x ∈ F, v x = u x := by
  by_cases he : E ⊆ F
  · exact ⟨u,hu,fun x hx => hb x (he hx),fun _ _ => rfl⟩
  obtain ⟨G,hg,hfg⟩ := A.over hf ⟨hf.1,he⟩
  obtain ⟨_,hn,w,hw,hz,hp⟩ := hf
  have hf' : A.Ex F G := ⟨hfg,hn,w,hw,hz,fun x hx => hp x (hg.1.1 hx)⟩
  obtain ⟨v,hv,hb',heq⟩ := extend_exposed hc (.step hr hg) hf' hu hb
  obtain ⟨t,ht⟩ := A.model.extend_of_cover hc
    (show A.model.facet G E from ⟨hr,hg⟩) v hv hb'
  refine ⟨v + t • A.slack G E,A.V.add_mem hv (A.V.smul_mem _ (A.sl hg).1),ht,?_⟩
  intro x hx
  simp [heq x hx,(A.sl hg).2.1 x (hfg hx)]
termination_by E.card
decreasing_by exact Finset.card_lt_card hg.2.1

theorem effect_width (hc : A.model.Cover) (hr : A.Reached E) (h : A.MaxFace F E)
    {u : Func L} (hu : u ∈ A.V) (hb : Effect F u) (x y : Top F E) :
    u x - u y ≤ 1 := by
  obtain ⟨v,hv,he,heq⟩ := extend_exposed hc hr h.1 hu hb
  have hi := agree_top hc hr h (A.V.sub_mem hv hu)
    (by intro z hz; simp [heq z hz]) x y
  simp only [Pi.sub_apply] at hi
  linarith [(he x x.2.1).2,(he y y.2.1).1]

/-- A saturated mass difference localizes the comparison. If a vanishes in
the difference and dominates |d| on the bottom, then d vanishes there too. -/
theorem saturated (hc : A.model.Cover) (hr : A.Reached E) (h : A.MaxFace F E)
    {m a d : Func L} (hm : m ∈ A.V) (ha : a ∈ A.V) (hd : d ∈ A.V)
    (hb : ∀ z ∈ F, m z ≤ 1 ∧ a z ≤ m z ∧ -a z ≤ d z ∧ d z ≤ a z)
    (x y : Top F E) (hs : m x - m y = 1) (hz : a x - a y = 0) :
    d x - d y = 0 := by
  have hp := effect_width hc hr h
    (A.V.sub_mem hm (A.V.smul_mem (1/2 : ℝ) (A.V.add_mem ha hd))) (by
      intro z hzf
      obtain ⟨h1,h2,h3,h4⟩ := hb z hzf
      simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      constructor <;> linarith) x y
  have hn := effect_width hc hr h
    (A.V.sub_mem hm (A.V.smul_mem (1/2 : ℝ) (A.V.sub_mem ha hd))) (by
      intro z hzf
      obtain ⟨h1,h2,h3,h4⟩ := hb z hzf
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      constructor <;> linarith) x y
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul] at hp hn
  linarith

private theorem both_bits {X : Type*} {P Q : X → Prop} {r : X → ℝ}
    (hb : ∀ x y, P x → Q y → r x - r y = 0 ∨ r x - r y = 1)
    (hp : ∃ x x', P x ∧ P x' ∧ r x ≠ r x') (hq : ∃ y, Q y) :
    ∃ x₀ x₁, P x₀ ∧ P x₁ ∧ ∀ y, Q y → r x₀ - r y = 0 ∧ r x₁ - r y = 1 := by
  obtain ⟨x,x',hx,hx',hne⟩ := hp
  obtain ⟨y,hy⟩ := hq
  obtain ⟨u,v,hu,hv,he⟩ : ∃ u v, P u ∧ P v ∧ r v - r u = 1 := by
    rcases hb x y hx hy with ha | ha <;> rcases hb x' y hx' hy with hc | hc
    · exact (hne (by linarith)).elim
    · exact ⟨x,x',hx,hx',by linarith⟩
    · exact ⟨x',x,hx',hx,by linarith⟩
    exact (hne (by linarith)).elim
  refine ⟨u,v,hu,hv,?_⟩
  intro z hz
  rcases hb u z hu hz with h | h <;> rcases hb v z hv hz with g | g <;>
    constructor <;> linarith

section
variable {P Q : Top F E → Prop}

/-- Two varying binary coordinates on one block obstruct extension on an
explicit exposed face. No full-dimensionality or facet test on that face
is needed. -/
theorem double_obstruction (hc : A.model.Cover) (hr : A.Reached E) (h : A.MaxFace F E)
    (all : ∀ x, P x ∨ Q x) {m a b : Func L}
    (hm : m ∈ A.V) (ha : a ∈ A.V) (hb : b ∈ A.V)
    (bot : ∀ z ∈ F, (m z = 0 ∧ a z = 0 ∧ b z = 0) ∨
      (m z = 1 ∧ (a z = 0 ∨ a z = 1) ∧ (b z = 0 ∨ b z = 1)))
    (mass : ∀ x y : Top F E, P x → Q y → m x - m y = 1)
    (av : ∃ y₀ y₁ : Top F E, Q y₀ ∧ Q y₁ ∧
      ∀ x, P x → a x - a y₀ = 0 ∧ a x - a y₁ = 1)
    (bv : ∃ x₀ x₁ : Top F E, P x₀ ∧ P x₁ ∧
      ∀ y, Q y → b x₀ - b y = 0 ∧ b x₁ - b y = 1) : False := by
  obtain ⟨y₀,y₁,hy₀,hy₁,ay⟩ := av
  obtain ⟨x₀,x₁,hx₀,hx₁,bx⟩ := bv
  let k := A.slack F E
  have hk : k ∈ A.V := (A.sl h).1
  have top (x y : Top F E) : k x = k y :=
    agree_top hc hr h hk (A.sl h).2.1 x y
  obtain ⟨r,hs⟩ := A.lift_binary hc hr h ha (by
    intro z hz
    rcases bot z hz with h0 | h1
    · exact .inl h0.2.1
    exact h1.2.1)
  let s := a + r • k
  have sm : s ∈ A.V := A.V.add_mem ha (A.V.smul_mem _ hk)
  have ss (z) (hz : z ∈ E) : s z = 0 ∨ s z = 1 := hs z hz
  have sp (x : Top F E) (hx : P x) : s x = 1 ∧ s y₁ = 0 := by
    have hd : s x - s y₁ = 1 := by
      simp only [s,Pi.add_apply,Pi.smul_apply,top x y₁]
      linarith [(ay x hx).2]
    rcases ss x x.2.1 with h' | h' <;> rcases ss y₁ y₁.2.1 with e' | e' <;>
      constructor <;> linarith
  let c := (1 : Func L) - m
  let f := b + c
  have cm := A.V.sub_mem A.unit hm
  have fm : f ∈ A.V := A.V.add_mem hb cm
  let t := -f y₁ / k y₁
  let g := f + t • k
  have gm : g ∈ A.V := A.V.add_mem fm (A.V.smul_mem _ hk)
  have gz (y : Top F E) (hy : Q y) : g y = 0 := by
    have he : f y = f y₁ := by
      simp only [f,c,Pi.add_apply,Pi.sub_apply,Pi.one_apply]
      linarith [(bx y hy).1,(bx y₁ hy₁).1,mass x₀ y hx₀ hy,mass x₀ y₁ hx₀ hy₁]
    have hk' : k y₁ ≠ 0 := ((A.sl h).2.2 _ y₁.2.1 y₁.2.2).ne'
    simp [g,he,t,top y y₁,div_mul_cancel₀ _ hk']
  have s0 (z) (hz : z ∈ F) : s z = a z := by
    simp [s,k,(A.sl h).2.1 z hz]
  have g0 (z) (hz : z ∈ F) : g z = f z := by
    simp [g,k,(A.sl h).2.1 z hz]
  have fb (z) (hz : z ∈ F) : 0 ≤ f z ∧ f z ≤ 1 := by
    simp only [f,c,Pi.add_apply,Pi.sub_apply,Pi.one_apply]
    rcases bot z hz with ⟨hm',_,hb'⟩ | ⟨hm',_,hb' | hb'⟩ <;> constructor <;> linarith
  have ex := A.zeros sm (fun z hz => by rcases ss z hz with h' | h' <;> linarith)
    y₁.2.1 (sp x₀ hx₀).2
  have ge : Effect (E.filter fun z => s z = 0) g := by
    intro z hz
    obtain ⟨he,he'⟩ := Finset.mem_filter.mp hz
    by_cases hf : z ∈ F
    · rw [g0 z hf]; exact fb z hf
    let w : Top F E := ⟨z,he,hf⟩
    rcases all w with hw | hw
    · have hw' : s z = 1 := (sp w hw).1
      linarith
    have hw' : g z = 0 := gz w hw
    simp [hw']
  obtain ⟨u,hu,ue,eq⟩ := extend_exposed hc hr ex gm ge
  have uy : u y₁ = 0 :=
    (eq y₁ (Finset.mem_filter.mpr ⟨y₁.2.1,(sp x₀ hx₀).2⟩)).trans (gz y₁ hy₁)
  have eq0 (z) (hz : z ∈ F) (hz' : a z = 0) : u z = f z :=
    (eq z (Finset.mem_filter.mpr ⟨h.1.1 hz,(s0 z hz).trans hz'⟩)).trans (g0 z hz)
  have db (z) (hz : z ∈ F) :
      m z ≤ 1 ∧ a z ≤ m z ∧ -a z ≤ (u-f) z ∧ (u-f) z ≤ a z := by
    have hu' := ue z (h.1.1 hz)
    have hf := fb z hz
    rw [Pi.sub_apply]
    rcases bot z hz with ⟨hm',ha',_⟩ | ⟨hm',ha' | ha',_⟩
    · rw [eq0 z hz ha']; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · rw [eq0 z hz ha']; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have sat (x) (hx : P x) : u x - u y₀ = b x - b y₀ - 1 := by
    have e := saturated hc hr h hm ha (A.V.sub_mem hu fm) db x y₀
      (mass x y₀ hx hy₀) (ay x hx).1
    simp only [f,c,Pi.sub_apply,Pi.add_apply,Pi.one_apply] at e
    linarith [mass x y₀ hx hy₀]
  have upper := effect_width hc hr h (A.V.sub_mem hu cm) (by
    intro z hz
    rcases bot z hz with ⟨hm',ha',hb'⟩ | ⟨hm',_⟩
    · simp [eq0 z hz ha',f,c,hb',hm']
    simpa [hm'] using ue z (h.1.1 hz)) x₁ y₁
  simp only [Pi.sub_apply,Pi.one_apply] at upper
  linarith [sat x₀ hx₀,sat x₁ hx₁,(bx y₀ hy₀).1,(bx y₀ hy₀).2,
    mass x₁ y₁ hx₁ hy₁,(ue x₀ x₀.2.1).1]
end

namespace Blocks
variable [Fintype I] (B : A.Blocks F E I J)

theorem normal (hc : A.model.Cover) (hr : A.Reached E) (h : A.MaxFace F E)
    {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hv : (B.data hc hr h).Vary) :
    (B.data hc hr h).Normal := by
  let M := B.data hc hr h
  rcases M.classify hv hne with hn | ⟨i,p,c,hip,htwo,_,vary,hc'⟩
  · exact hn
  let P (x : Top F E) := c x = i
  let Q (y : Top F E) := c y = p
  obtain ⟨x,x',hx,hx',hxx⟩ := vary i
  obtain ⟨y,y',hy,hy',hyy⟩ := vary p
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hyy
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hxx
  have mass (u v) (hu : P u) (hv : Q v) : M.mass u i - M.mass v i = 1 := by
    change c u = i at hu
    change c v = p at hv
    simpa [e,hu,hv,hip] using hc' u v i
  exfalso
  apply double_obstruction (P := P) (Q := Q) hc hr h (fun x => htwo (c x))
    (B.mem i B.unit) (B.mem i j) (B.mem i l) _ mass
  · obtain ⟨y₀,y₁,hy₀,hy₁,he⟩ := both_bits (P := Q) (Q := P)
      (r := fun z => -B.q i j z)
      (fun v u hv hu => by
        rw [neg_sub_neg]
        exact M.positive_mass (mass u v hu hv) j)
      ⟨y,y',hy,hy',fun e' => hj (neg_injective e')⟩ ⟨x,hx⟩
    exact ⟨y₀,y₁,hy₀,hy₁,fun u hu => by simpa only [neg_sub_neg] using he u hu⟩
  · exact both_bits (r := B.q i l ∘ Subtype.val)
      (fun u v hu hv => M.positive_mass (mass u v hu hv) l)
      ⟨x,x',hx,hx',hl⟩ ⟨y,hy⟩
  · intro z hz
    obtain ⟨k,hk,hk'⟩ := B.support z hz
    by_cases he : i = k
    · subst k
      exact .inr ⟨hk,B.bin z hz i j,B.bin z hz i l⟩
    exact .inl ⟨hk' i he _,hk' i he _,hk' i he _⟩

/-- The exceptional case has been removed at the level of actual effects.
Realize the remaining block vectors in their original ambient spaces. -/
theorem normal_vertices (hc : A.model.Cover) (hr : A.Reached E) (h : A.MaxFace F E)
    {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hv : (B.data hc hr h).Vary)
    {D : I → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module ℝ (D i)]
    {K : ∀ i, Set (D i)} {f : ∀ i, J → D i →ₗ[ℝ] ℝ} {p : Top F E → ∀ i, D i}
    (H : ∀ i, Presentation (K i) (f i) B.unit)
    (coord : ∀ (x : Top F E) i j, B.q i j x = f i j (p x i)) :
    ∃ (s : ℝ) (c : Top F E → I) (w : ∀ i, D i) (q : ∀ x, D (c x)),
      (s = 1 ∨ s = -1) ∧ Function.Surjective c ∧
      (∀ x, q x ∈ (convexHull ℝ (K (c x))).extremePoints ℝ) ∧
      ∀ x, p x = w + s • Pi.single (c x) (q x) :=
  Data.normal_vertices (M := B.data hc hr h) (p := p) H coord hne (B.normal hc hr h hne hv)

#print axioms normal
#print axioms normal_vertices
end Blocks
#print axioms extend_exposed
#print axioms double_obstruction
end Winter.Cloud
