import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Join blocks in the classification of sharp polytopes.
Use all binary effects in each block, padded by repeats as necessary.
X labels vertices of the opposite layer, I indexes the join factors,
and J indexes the effects in each block.
-/
noncomputable section
open scoped Classical
namespace WinterBlocks
variable {X I J : Type*}

def e (i t : I) : ℝ := if t = i then 1 else 0

structure Data (X I J : Type*) where
  v : X → I → J → ℝ
  one : J
  integral : ∀ x y i j, v x i j - v y i j = -1 ∨
    v x i j - v y i j = 0 ∨ v x i j - v y i j = 1
  /-- Two binary effects on different join parts can be added. -/
  pair : ∀ x y i k, i ≠ k → ∀ j l, v x i j - v y i j +
    (v x k l - v y k l) ≤ 1
  /-- The effect family contains complements in each block. -/
  complement : ∀ i j, ∃ l, ∀ x y, v x i l - v y i l =
    (v x i one - v y i one) - (v x i j - v y i j)
  sep : ∀ x y, x ≠ y → ∃ i j, v x i j - v y i j = 1

namespace Data
variable (M : Data X I J)

def mass (x : X) (i : I) := M.v x i M.one

theorem one_block {x y : X} {i : I} {j : J} (h : M.v x i j - M.v y i j = 1)
    (k : I) (hk : k ≠ i) (l : J) : M.v x k l ≤ M.v y k l := by
  linarith [M.pair x y k i hk l j]

theorem positive_mass {x y : X} {i : I}
    (h : M.mass x i - M.mass y i = 1) (j : J) :
    M.v x i j - M.v y i j = 0 ∨ M.v x i j - M.v y i j = 1 := by
  obtain ⟨l,hl⟩ := M.complement i j
  unfold mass at h
  rcases M.integral x y i j with ha | ha | ha
  · rcases M.integral x y i l with hb | hb | hb <;> linarith [hl x y]
  · exact Or.inl ha
  · exact Or.inr ha

/-- The coordinate form of the two alternatives in Lemma 3. -/
theorem split {x y : X} (hne : x ≠ y) :
    (M.mass x = M.mass y ∧ ∃ i : I, ∀ k, k ≠ i → M.v x k = M.v y k) ∨
    ∃ i l : I, i ≠ l ∧ (∀ k, M.mass x k - M.mass y k = e i k - e l k) ∧
      (∀ k, k ≠ i → k ≠ l → M.v x k = M.v y k) ∧
      (∀ j, M.v x i j - M.v y i j = 0 ∨ M.v x i j - M.v y i j = 1) ∧
      (∀ j, M.v y l j - M.v x l j = 0 ∨ M.v y l j - M.v x l j = 1) := by
  obtain ⟨i,j,hj⟩ := M.sep x y hne
  obtain ⟨l,b,hb⟩ := M.sep y x hne.symm
  have rest (k : I) (hki : k ≠ i) (hkl : k ≠ l) : M.v x k = M.v y k := by
    funext q
    exact le_antisymm (M.one_block hj k hki q) (M.one_block hb k hkl q)
  by_cases hil : i = l
  · subst l
    refine Or.inl ⟨?_,i,fun k hk => rest k hk hk⟩
    funext k
    by_cases hki : k = i
    · subst k
      obtain ⟨p,hp⟩ := M.complement i j
      obtain ⟨q,hq⟩ := M.complement i b
      have low : 0 ≤ M.v x i M.one - M.v y i M.one := by
        rcases M.integral x y i p with h | h | h <;> linarith [hp x y]
      have high : 0 ≤ M.v y i M.one - M.v x i M.one := by
        rcases M.integral y x i q with h | h | h <;> linarith [hq y x]
      unfold mass
      linarith
    exact congrFun (rest k hki hki) M.one
  have hmi : M.mass x i - M.mass y i = 1 := by
    obtain ⟨p,hp⟩ := M.complement i j
    unfold mass
    have h := M.one_block hb i hil p
    rcases M.integral x y i M.one with h' | h' | h' <;> linarith [hp x y]
  have hml : M.mass y l - M.mass x l = 1 := by
    obtain ⟨p,hp⟩ := M.complement l b
    unfold mass
    have h := M.one_block hj l (Ne.symm hil) p
    rcases M.integral y x l M.one with h' | h' | h' <;> linarith [hp y x]
  refine Or.inr ⟨i,l,hil,?_,rest,M.positive_mass hmi,M.positive_mass hml⟩
  intro k
  by_cases hki : k = i
  · subst k
    simpa [e,hil] using hmi
  by_cases hkl : k = l
  · subst k
    simp [e,hki]
    linarith
  simp [e,hki,hkl,mass,rest k hki hkl]

theorem mixed {x y : X} {i l : I} (hil : i ≠ l)
    (h : ∀ t, M.mass x t - M.mass y t = e i t - e l t) :
    (∀ k, k ≠ i → k ≠ l → M.v x k = M.v y k) ∧
    (∀ j, M.v x i j - M.v y i j = 0 ∨ M.v x i j - M.v y i j = 1) := by
  have hmi : M.mass x i - M.mass y i = 1 := by simpa [e,hil] using h i
  have hml : M.mass y l - M.mass x l = 1 := by
    have hl := h l
    simp [e,hil.symm] at hl
    linarith
  refine ⟨?_,M.positive_mass hmi⟩
  intro k hki hkl
  funext j
  exact le_antisymm (M.one_block hmi k hki j) (M.one_block hml k hkl j)

theorem root {x y : X} (h : M.mass x ≠ M.mass y) :
    ∃ i l : I, i ≠ l ∧ ∀ k, M.mass x k - M.mass y k = e i k - e l k := by
  rcases M.split (show x ≠ y from fun he => h (congrArg _ he)) with h0 | ⟨i,l,h1,h2,_⟩
  · exact (h h0.1).elim
  exact ⟨i,l,h1,h2⟩
end Data

namespace Data
variable (M : Data X I J)

def Root (o x : X) (i j : I) : Prop :=
  i ≠ j ∧ ∀ t, M.mass x t - M.mass o t = e i t - e j t

theorem common_index {o x y : X} {i j k l : I}
    (hx : M.Root o x i j) (hy : M.Root o y k l) : i = k ∨ j = l := by
  by_contra! h
  obtain ⟨hik,hjl⟩ := h
  have hi : M.mass x i - M.mass o i = 1 := by simpa [e,hx.1] using hx.2 i
  have hl : M.mass y l - M.mass o l = -1 := by simpa [e,hy.1.symm] using hy.2 l
  have hil : i ≠ l := by
    intro he
    subst l
    unfold mass at hi hl
    rcases M.integral x y i M.one with h | h | h <;> linarith
  have hi' : M.mass y i - M.mass o i = 0 := by simpa [e,hik,hil] using hy.2 i
  have hl' : M.mass x l - M.mass o l = 0 := by
    simpa [e,hil.symm,hjl.symm] using hx.2 l
  unfold mass at hi hl hi' hl'
  linarith [M.pair x y i l hil M.one M.one]

/-- A pairwise intersecting family of ordered pairs sharing a first
or a second coordinate is a star. -/
theorem star (o a : X) {i j : I} (ha : M.Root o a i j) :
    (∀ x k l, M.Root o x k l → j = l) ∨
    (∀ x k l, M.Root o x k l → i = k) := by
  by_cases h : ∀ x k l, M.Root o x k l → j = l
  · exact .inl h
  push Not at h
  obtain ⟨x,k,l,hx,hne⟩ := h
  have hik := (M.common_index ha hx).resolve_right hne
  right
  intro y p q hy
  rcases M.common_index ha hy with h | h
  · exact h
  have hlq : l ≠ q := fun he => hne (h.trans he.symm)
  exact hik.trans ((M.common_index hx hy).resolve_right hlq)

/-- Translation cancels in differences, and the sign is globally fixed. -/
def Oriented (s : ℝ) (c : X → I) : Prop :=
  ∀ x y t, M.mass x t - M.mass y t = s * (e (c x) t - e (c y) t)

theorem orientation {o a : X} (h : M.mass a ≠ M.mass o) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ c : X → I, M.Oriented s c := by
  obtain ⟨i,j,hij,hroot⟩ := M.root h
  rcases M.star o a ⟨hij,hroot⟩ with hstar | hstar
  · have hc (x : X) : ∃ k, ∀ t, M.mass x t - M.mass o t = e k t - e j t := by
      by_cases he : M.mass x = M.mass o
      · exact ⟨j,by simp [he]⟩
      obtain ⟨k,l,hkl,hx⟩ := M.root he
      rw [hstar x k l ⟨hkl,hx⟩]
      exact ⟨k,hx⟩
    choose c hc using hc
    refine ⟨1,Or.inl rfl,c,?_⟩
    intro x y t
    linarith [hc x t,hc y t]
  have hc (x : X) : ∃ l, ∀ t, M.mass x t - M.mass o t = e i t - e l t := by
    by_cases he : M.mass x = M.mass o
    · exact ⟨i,by simp [he]⟩
    obtain ⟨k,l,hkl,hx⟩ := M.root he
    rw [hstar x k l ⟨hkl,hx⟩]
    exact ⟨l,hx⟩
  choose c hc using hc
  refine ⟨-1,Or.inr rfl,c,?_⟩
  intro x y t
  linarith [hc x t,hc y t]

theorem outside {s : ℝ} {c : X → I} (hs : s = 1 ∨ s = -1)
    (hc : M.Oriented s c) {x y : X} (hxy : c x ≠ c y) (i : I)
    (hix : i ≠ c x) (hiy : i ≠ c y) : M.v x i = M.v y i := by
  rcases hs with rfl | rfl
  · exact (M.mixed hxy (by intro t; simpa using hc x y t)).1 i hix hiy
  exact (M.mixed (x := y) (y := x) hxy
    (by intro t; linarith [hc x y t])).1 i hix hiy |>.symm

theorem sign_block {s : ℝ} {c : X → I} (hs : s = 1 ∨ s = -1)
    (hc : M.Oriented s c) {x y : X} (hxy : c x ≠ c y) (j : J) :
    M.v x (c x) j - M.v y (c x) j = 0 ∨ M.v x (c x) j - M.v y (c x) j = s := by
  rcases hs with rfl | rfl
  · exact (M.mixed hxy (by intro t; simpa using hc x y t)).2 j
  rcases (M.mixed (x := y) (y := x) hxy
      (by intro t; linarith [hc x y t])).2 j with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
/-- A failure to vary in one of the join factors splits off a join.
This hypothesis removes precisely that situation at the level of labels. -/
def Vary : Prop := ∀ i, ∃ x y, M.v x i ≠ M.v y i

theorem internal {x y : X} (hm : M.mass x = M.mass y)
    {i : I} (hv : M.v x i ≠ M.v y i) (k : I) (hk : k ≠ i) : M.v x k = M.v y k := by
  rcases M.split (show x ≠ y from fun h => hv (h ▸ rfl)) with
    ⟨_,l,hl⟩ | ⟨l,b,hne,hh,_⟩
  · by_cases hi : i = l
    · exact hl k (hi ▸ hk)
    exact (hv (hl i hi)).elim
  have h := hh l
  simp [e,hm,hne] at h

theorem forced_block {x y z : X} (hxy : M.mass x = M.mass y)
    (hxz : M.mass x = M.mass z) {i : I} (hv : M.v x i ≠ M.v y i)
    (k : I) (hk : k ≠ i) : M.v z k = M.v x k := by
  by_cases h : M.v x i = M.v z i
  · have hyz : M.v y i ≠ M.v z i := fun e' => hv (h.trans e'.symm)
    exact ((M.internal (hxy.symm.trans hxz) hyz k hk).symm).trans
      (M.internal hxy hv k hk).symm
  exact (M.internal hxz h k hk).symm

theorem mass_varies (hv : M.Vary) {i l : I} (hil : i ≠ l) :
    ∃ x y, M.mass x ≠ M.mass y := by
  obtain ⟨x,y,h⟩ := hv i
  obtain ⟨z,w,h'⟩ := hv l
  by_contra! eq
  exact h' ((M.forced_block (eq x y) (eq x z) h l hil.symm).trans
    (M.forced_block (eq x y) (eq x w) h l hil.symm).symm)

theorem onto (hv : M.Vary) {s : ℝ} {c : X → I} (hs : s = 1 ∨ s = -1)
    (hc : M.Oriented s c) {x y : X} (hm : M.mass x ≠ M.mass y) :
    Function.Surjective c := by
  have hn : c x ≠ c y := by
    intro e'
    apply hm
    funext i
    have h := hc x y i
    simpa [e',sub_eq_zero] using h
  intro i
  by_contra! h
  obtain ⟨p,q,hpq⟩ := hv i
  have eq (z : X) : M.v z i = M.v x i := by
    by_cases hz : c z = c x
    · exact (M.outside hs hc (hz ▸ hn : c z ≠ c y) i (h z).symm (h y).symm).trans
        (M.outside hs hc hn i (h x).symm (h y).symm).symm
    exact M.outside hs hc hz i (h z).symm (h x).symm
  exact hpq ((eq p).trans (eq q).symm)

def OffConstant (c : X → I) : Prop :=
  ∀ i x y, c x ≠ i → c y ≠ i → M.v x i = M.v y i

/-- After translating by w, each label lies entirely in its designated
block, is normalized there, and is binary there, up to the common sign. -/
def Normal : Prop :=
  ∃ (s : ℝ) (c : X → I) (w : I → J → ℝ), (s = 1 ∨ s = -1) ∧
    Function.Surjective c ∧
    (∀ x i, i ≠ c x → M.v x i = w i) ∧
    (∀ x, M.v x (c x) M.one - w (c x) M.one = s) ∧
    (∀ x j, M.v x (c x) j - w (c x) j = 0 ∨ M.v x (c x) j - w (c x) j = s)

theorem normalize {a b : I} (hab : a ≠ b) {s : ℝ} {c : X → I}
    (hs : s = 1 ∨ s = -1) (hc : M.Oriented s c) (ho : Function.Surjective c)
    (hconst : M.OffConstant c) : M.Normal := by
  have ex (i : I) : ∃ x, c x ≠ i := by
    by_cases h : a = i
    · obtain ⟨x,hx⟩ := ho b
      exact ⟨x,fun e' => hab (h.trans (e'.symm.trans hx))⟩
    obtain ⟨x,hx⟩ := ho a
    exact ⟨x,hx ▸ h⟩
  choose z hz using ex
  refine ⟨s,c,(fun i => M.v (z i) i),hs,ho,?_,?_,?_⟩
  · exact fun x i hi => hconst i x (z i) hi.symm (hz i)
  · intro x
    have h := hc x (z (c x)) (c x)
    simpa [e,(hz (c x)).symm,mass] using h
  exact fun x j => M.sign_block hs hc (hz (c x)).symm j

/-- The exceptional two-class possibility consists of variations in
one and the same block on both sides, with constant coordinates of
the other block inside each side. -/
def Exceptional : Prop :=
  ∃ (i p : I) (c : X → I), i ≠ p ∧ (∀ k, k = i ∨ k = p) ∧
    (∀ x y, c x = c y → M.v x p = M.v y p) ∧
    (∀ k, ∃ x y, c x = k ∧ c y = k ∧ M.v x i ≠ M.v y i) ∧
    M.Oriented 1 c

theorem classify (hv : M.Vary) {a b : I} (hab : a ≠ b) : M.Normal ∨ M.Exceptional := by
  obtain ⟨r,t,hmt⟩ := M.mass_varies hv hab
  obtain ⟨s,hs,c,hc⟩ := M.orientation hmt
  have ho := M.onto hv hs hc hmt
  by_cases ok : M.OffConstant c
  · exact Or.inl (M.normalize hab hs hc ho ok)
  unfold OffConstant at ok
  push Not at ok
  obtain ⟨i,x,y,hxi,hyi,hvxy⟩ := ok
  have hxy : c x = c y := by
    by_contra h
    exact hvxy (M.outside hs hc h i hxi.symm hyi.symm)
  let p := c x
  have hip : i ≠ p := hxi.symm
  have two (k : I) : k = i ∨ k = p := by
    by_contra! h
    obtain ⟨z,hz⟩ := ho k
    have hxz : c x ≠ c z := fun e' => h.2 (hz.symm.trans e'.symm)
    have hyz : c y ≠ c z := hxy ▸ hxz
    have hiz : i ≠ c z := fun e' => h.1 (hz.symm.trans e'.symm)
    exact hvxy ((M.outside hs hc hxz i hxi.symm hiz).trans
      (M.outside hs hc hyz i hyi.symm hiz).symm)
  have same {u v : X} (h : c u = c v) : M.mass u = M.mass v := by
    funext j
    have hh := hc u v j
    simpa [h,sub_eq_zero] using hh
  have px (z : X) (hz : c z = p) : M.v z p = M.v x p :=
    M.forced_block (same hxy) (same hz.symm) hvxy p hip.symm
  let d : X → I := fun z => if c z = i then p else i
  have swap (z : X) (k : I) : e (d z) k = e i k + e p k - e (c z) k := by
    rcases two (c z) with hi | hp
    · simp [d,hi]
    simp [d,hp,hip.symm]
  have hd : M.Oriented (-s) d := by
    intro u v k
    rw [swap u k,swap v k,hc u v k]
    ring
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  have ho' := M.onto hv hs' hd hmt
  by_cases good : M.OffConstant d
  · exact Or.inl (M.normalize hab hs' hd ho' good)
  have exi : ∃ u v, c u = i ∧ c v = i ∧ M.v u i ≠ M.v v i := by
    by_contra! h
    apply good
    intro k u v hu hv'
    rcases two k with hk | hk
    · subst k
      have hui : c u = i := by by_contra he; simp [d,he] at hu
      have hvi : c v = i := by by_contra he; simp [d,he] at hv'
      exact h u v hui hvi
    subst k
    have hup : c u = p := (two (c u)).resolve_left (by intro he; simp [d,he] at hu)
    have hvp : c v = p := (two (c v)).resolve_left (by intro he; simp [d,he] at hv')
    exact (px u hup).trans (px v hvp).symm
  have vary (k : I) : ∃ u v, c u = k ∧ c v = k ∧ M.v u i ≠ M.v v i := by
    rcases two k with h | h
    · rw [h]; exact exi
    exact ⟨x,y,h.symm,hxy.symm.trans h.symm,hvxy⟩
  have flat (u v : X) (huv : c u = c v) : M.v u p = M.v v p := by
    obtain ⟨z,w,hz,hw,hzw⟩ := vary (c u)
    have eq (r : X) (hr : c r = c u) : M.v r p = M.v z p :=
      M.forced_block (same (hz.trans hw.symm)) (same (hz.trans hr.symm)) hzw p hip.symm
    exact (eq u rfl).trans (eq v huv.symm).symm
  right
  rcases hs with rfl | rfl
  · exact ⟨i,p,c,hip,two,flat,vary,hc⟩
  have inj (u v : X) (h : d u = d v) : c u = c v := by
    rcases two (c u) with hu | hu <;> rcases two (c v) with hv | hv <;>
      simp [d,hu,hv,hip,hip.symm] at h ⊢
  refine ⟨i,p,d,hip,two,fun u v h => flat u v (inj u v h),?_,by simpa using hd⟩
  intro k
  obtain ⟨z,hz⟩ := ho' k
  obtain ⟨u,v,hu,hv',hne⟩ := vary (c z)
  have eq (w : X) (hw : c w = c z) : d w = k := by
    unfold d at hz ⊢
    rw [hw,hz]
  exact ⟨u,v,eq u hu,eq v hv',hne⟩

/-- The geometric facet coordinates distinguish directions. -/
def Detects (atom : I → J → Prop) : Prop :=
  ∀ i x y, M.v x i ≠ M.v y i → ∃ j, atom i j ∧ M.v x i j ≠ M.v y i j

/-- Two exceptional classes with a facet coordinate constant on the
first and attaining both binary levels on the second. -/
structure Witness (atom : I → J → Prop) where
  i : I
  p : I
  side : X → Prop
  j : J
  z : ℝ
  distinct : i ≠ p
  covers : ∀ k, k = i ∨ k = p
  facet : atom i j
  first : ∀ x, side x → M.v x i j = z
  firstVar : ∃ x y, side x ∧ side y ∧ M.v x i ≠ M.v y i
  second : ∀ x, ¬ side x → M.v x i j = z ∨ M.v x i j = z - 1
  secondVar : ∃ y y', ¬ side y ∧ ¬ side y' ∧ M.v y i j = z ∧ M.v y' i j = z - 1
  fixed : ∀ b, ∃ q : ℝ, (q = 0 ∨ q = 1) ∧ ∀ x y, side x → ¬side y →
    M.v y p b - M.v x p b = q

theorem witness {atom : I → J → Prop} (ha : M.Detects atom) (he : M.Exceptional) :
    Nonempty (M.Witness atom) := by
  obtain ⟨i,p,c,hip,htwo,hflat,hvar,hc⟩ := he
  obtain ⟨x,x',hx,hx',hxx⟩ := hvar i
  obtain ⟨y,y',hy,hy',hyy⟩ := hvar p
  obtain ⟨j,hj,hjj⟩ := ha i y y' hyy
  have sign {a b : X} (ha' : c a = i) (hb : c b = p) :
      M.v a i j - M.v b i j = 0 ∨ M.v a i j - M.v b i j = 1 := by
    have hne : c a ≠ c b := by rw [ha',hb]; exact hip
    simpa [ha'] using M.sign_block (.inl rfl) hc hne j
  let z := M.v x i j
  have sy : M.v y i j = z ∨ M.v y i j = z - 1 := by
    unfold z
    rcases sign hx hy with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  have sy' : M.v y' i j = z ∨ M.v y' i j = z - 1 := by
    unfold z
    rcases sign hx hy' with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  obtain ⟨u,v,hu,hv,huz,hvz⟩ :
      ∃ u v, c u = p ∧ c v = p ∧ M.v u i j = z ∧ M.v v i j = z - 1 := by
    rcases sy with h | h <;> rcases sy' with h' | h'
    · exact (hjj (h.trans h'.symm)).elim
    · exact ⟨y,y',hy,hy',h,h'⟩
    · exact ⟨y',y,hy',hy,h',h⟩
    · exact (hjj (h.trans h'.symm)).elim
  refine ⟨⟨i,p,(fun x => c x = i),j,z,hip,htwo,hj,?_,⟨x,x',hx,hx',hxx⟩,?_,?_,?_⟩⟩
  · intro a haa
    rcases sign haa hu with h | h <;> rcases sign haa hv with h' | h' <;> linarith
  · intro a haa
    have hp := (htwo (c a)).resolve_left haa
    unfold z
    rcases sign hx hp with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  · exact ⟨u,v,by rw [hu]; exact hip.symm,by rw [hv]; exact hip.symm,huz,hvz⟩
  intro b
  have hyx : c y ≠ c x := by rw [hy,hx]; exact hip.symm
  refine ⟨M.v y p b - M.v x p b,?_,?_⟩
  · simpa [hy] using M.sign_block (.inl rfl) hc hyx b
  intro a d hsa hsd
  have hd := (htwo (c d)).resolve_left hsd
  rw [hflat a x (hsa.trans hx.symm),hflat d y (hd.trans hy.symm)]

theorem normal_or_witness (hv : M.Vary) {a b : I} (hab : a ≠ b)
    {atom : I → J → Prop} (ha : M.Detects atom) : M.Normal ∨ Nonempty (M.Witness atom) :=
  (M.classify hv hab).imp_right (M.witness ha)
end Data

#print axioms Data.split
#print axioms Data.orientation
#print axioms Data.classify
#print axioms Data.witness
#print axioms Data.normal_or_witness
end WinterBlocks
namespace WinterBlocks
open scoped Classical
noncomputable section

variable {X I J B C : Type*}

/-- A lower layer is the join of two sets of vertices B,C. The upper
layer is indexed by X. We keep explicit evaluations on all three sets. -/
structure Eval (B C X : Type*) where
  left : B → ℝ
  right : C → ℝ
  top : X → ℝ

def Vanishes (h g : Eval B C X) : Prop :=
  (∀ x, h.left x = 0 → g.left x = 0) ∧
  (∀ x, h.right x = 0 → g.right x = 0) ∧
  (∀ x, h.top x = 0 → g.top x = 0)

def Positive (h : Eval B C X) : Prop :=
  (∀ x, 0 ≤ h.left x) ∧ (∀ x, 0 ≤ h.right x) ∧ (∀ x, 0 ≤ h.top x)

def Scaled (h g : Eval B C X) (r : ℝ) : Prop :=
  (∀ x, g.left x = r * h.left x) ∧
  (∀ x, g.right x = r * h.right x) ∧
  (∀ x, g.top x = r * h.top x)

/-- A supporting zero set affinely spans a hyperplane if every affine
function vanishing on it is proportional to its slack. -/
def Hyperplane (S : Eval B C X → Prop) (h : Eval B C X) : Prop :=
  ∀ g, S g → Vanishes h g → ∃ r, Scaled h g r

/-- Only the indicated consequence of the extremal-pair condition is needed. -/
def Cover (S : Eval B C X → Prop) : Prop :=
  ∀ h, S h → Positive h → Hyperplane S h → ∀ f, S f → ∀ x y,
    (∃ b, h.left b = 0 ∧ (f.left x ≤ f.left b ∨ f.left b ≤ f.right y)) ∨
    (∃ b, h.right b = 0 ∧ (f.left x ≤ f.right b ∨ f.right b ≤ f.right y)) ∨
    (∃ b, h.top b = 0 ∧ (f.left x ≤ f.top b ∨ f.top b ≤ f.right y))

def Binary {U : Type*} (f : U → ℝ) : Prop := ∀ u, f u = 0 ∨ f u = 1

namespace Data
variable {M : Data X I J} {atom : I → J → Prop}
namespace Witness
variable (W : M.Witness atom)

def U (x : X) : ℝ := M.v x W.i W.j - W.z
def V (x : X) : ℝ := if W.side x then 0 else 1

/-- If the other factor is a point, the zero mass facet has top
layer indexed by the first side. Here we rule out both options
"singleton" and "all widths preserved" for that layer. -/
theorem drop :
    (∃ x y, W.side x ∧ W.side y ∧ M.v x W.i ≠ M.v y W.i) ∧
    ∃ j, atom W.i j ∧ ∀ x y, W.side x → W.side y →
      M.v x W.i j - M.v y W.i j = 0 := by
  refine ⟨W.firstVar,W.j,W.facet,?_⟩
  intro x y hx hy
  rw [W.first x hx,W.first y hy,sub_self]

/-- A second block with at least two vertices supplies two binary
functions b,d. The first is a facet slack, one at the fixed vertex
and at a distinct vertex. The other is zero at the fixed vertex and
one at that distinct vertex. The assumptions 'generate' and 'restrict'
express ordinary linear extension modulo the layer height. -/
structure Cross (B C : Type*) where
  S : Eval B C X → Prop
  a : B → ℝ
  b : C → ℝ
  d : C → ℝ
  ba : Binary a
  bb : Binary b
  bd : Binary d
  lmax : ∃ x, a x = 1
  rmax : ∃ y, b y = 1 ∧ d y = 1
  generate : ∀ r s t u : ℝ, S ⟨fun x => r*a x,fun y => s*b y + t*d y,
    fun x => r*W.U x + s*W.V x + u⟩
  leftFacet : ∀ g, S g → (∀ x, a x = 0 → g.left x = 0) →
    ∃ r : ℝ, ∀ x, g.left x = r*a x
  rightFacet : ∀ g, S g → (∀ y, b y = 0 → g.right y = 0) →
    ∃ s : ℝ, ∀ y, g.right y = s*b y
  restrict : ∀ g, S g → ∀ r s : ℝ, (∀ x, g.left x = r*a x) →
    (∀ y, g.right y = s*b y) → ∃ u : ℝ, ∀ x, g.top x = r*W.U x + s*W.V x + u

namespace Cross
variable {W : M.Witness atom} (G : W.Cross B C)

def h : Eval B C X := ⟨G.a,G.b,fun x => W.U x + W.V x⟩
def f : Eval B C X := ⟨fun x => 2 * G.a x,fun y => -G.b y - G.d y,
  fun x => 2 * W.U x - W.V x + 3/2⟩

theorem h_mem : G.S G.h := by
  simpa [h] using G.generate 1 1 0 0

theorem f_mem : G.S G.f := by
  simpa [f, sub_eq_add_neg] using G.generate 2 (-1) (-1) (3/2)

theorem h_nonneg : Positive G.h := by
  refine ⟨?_,?_,?_⟩
  · intro x
    change 0 ≤ G.a x
    rcases G.ba x with h | h <;> linarith
  · intro y
    change 0 ≤ G.b y
    rcases G.bb y with h | h <;> linarith
  intro x
  change 0 ≤ W.U x + W.V x
  by_cases hx : W.side x
  · simp [U,V,hx,W.first x hx]
  simp only [U,V,if_neg hx]
  rcases W.second x hx with h | h <;> linarith

theorem h_spans : Hyperplane G.S G.h := by
  intro g hg hz
  obtain ⟨r,hr⟩ := G.leftFacet g hg hz.1
  obtain ⟨s,hs⟩ := G.rightFacet g hg hz.2.1
  obtain ⟨u,hu⟩ := G.restrict g hg r s hr hs
  obtain ⟨x,_,hx,_,_⟩ := W.firstVar
  obtain ⟨_,y,_,hy,_,hyy⟩ := W.secondVar
  have ux : W.U x = 0 := by simp [U,W.first x hx]
  have vx : W.V x = 0 := by simp [V,hx]
  have uy : W.U y = -1 := by unfold U; linarith
  have vy : W.V y = 1 := by simp [V,hy]
  have gx := hz.2.2 x (by simp [h,ux,vx])
  have gy := hz.2.2 y (by simp [h,uy,vy])
  rw [hu x,ux,vx] at gx
  rw [hu y,uy,vy] at gy
  have hu0 : u = 0 := by linarith
  have hrs : r = s := by linarith
  subst s u
  refine ⟨r,hr,hs,?_⟩
  intro z
  rw [hu z]
  simp [h,mul_add]

/-- The explicit objective f brackets all zeros of h strictly.
This rules out the exceptional configuration for a nonpoint second
factor without assuming that the constructed zero set is a facet. -/
theorem obstruction : ¬ Cover G.S := by
  intro hc
  obtain ⟨x,hx⟩ := G.lmax
  obtain ⟨y,hy,hyd⟩ := G.rmax
  have hi : G.f.left x = 2 := by simp [f,hx]
  have lo : G.f.right y = -2 := by simp [f,hy,hyd]; norm_num
  rcases hc _ G.h_mem G.h_nonneg G.h_spans _ G.f_mem x y with
      ⟨z,hz,hz'⟩ | ⟨z,hz,hz'⟩ | ⟨z,hz,hz'⟩
  · change G.a z = 0 at hz
    rw [hi,lo] at hz'
    norm_num [f,hz] at hz'
  · change G.b z = 0 at hz
    rw [hi,lo] at hz'
    simp only [f] at hz'
    rcases G.bd z with h | h <;> rcases hz' with h' | h' <;> linarith
  rw [hi,lo] at hz'
  change W.U z + W.V z = 0 at hz
  simp only [f] at hz'
  have hb : W.V z = 0 ∨ W.V z = 1 := by by_cases he : W.side z <;> simp [V,he]
  rcases hb with h | h <;> rcases hz' with h' | h' <;> linarith
end Cross
end Witness

/-- Point-block case. The first-side layer must collapse or retain
all facet widths if its mass-zero face is not itself a product.
This is the geometric consequence of the preceding prism/pyramid
lemmas in the paper, supplied separately here. -/
def LayerAlternative (W : M.Witness atom) : Prop :=
  (∀ x y, W.side x → W.side y → M.v x W.i = M.v y W.i) ∨
  (∀ j, atom W.i j → ∃ x y, W.side x ∧ W.side y ∧ M.v x W.i j - M.v y W.i j = 1)

theorem excluded (W : M.Witness atom) : ¬ LayerAlternative W := by
  obtain ⟨⟨x,y,hx,hy,hne⟩,j,hj,hzero⟩ := W.drop
  rintro (h | h)
  · exact hne (h x y hx hy)
  obtain ⟨u,v,hu,hv,heq⟩ := h j hj
  linarith [hzero u v hu hv]

/-- The join-layer theorem. The nonpoint case uses only affine
restriction, the two local facet tests and extremal-pair coverage.
The point case invokes the explicit layer alternative above. -/
theorem join_layer {a b : I} (hab : a ≠ b) (hv : M.Vary) (ha : M.Detects atom)
    (Block : I → Type*) (ht : ∀ W : M.Witness atom,
        LayerAlternative W ∨ ∃ G : W.Cross (Block W.i) (Block W.p), Cover G.S) :
    M.Normal := by
  rcases M.normal_or_witness hv hab ha with h | hw
  · exact h
  obtain ⟨w⟩ := hw
  rcases ht w with h | ⟨G,hG⟩
  · exact (excluded w h).elim
  exact (G.obstruction hG).elim

#print axioms Witness.drop
#print axioms Witness.Cross.h_spans
#print axioms Witness.Cross.obstruction
#print axioms excluded
#print axioms join_layer
end Data
end
end WinterBlocks


