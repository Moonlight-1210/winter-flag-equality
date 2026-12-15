import WinterNoJoin
import WinterNoProduct

/-!
The supporting rectangle branch of the minimal counterexample argument.
Both projected bodies must be centrally symmetric about compatible centers.
-/

noncomputable section
open Set Module Winter
namespace WinterSlices
universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Set (ℝ × E)} {T : Set (ℝ × F)}

theorem Layered.center_height (hk : Layered K) (hc : HasCenter K) :
    ∃ a : E, ∀ t x, (t,x) ∈ K → (1-t,a-x) ∈ K := by
  obtain ⟨⟨s,a⟩,ha⟩ := hc
  obtain ⟨x,hx⟩ := hk.both.1
  obtain ⟨y,hy⟩ := hk.both.2
  have h1 : s-0 ≤ 1 := (hk.decompose (t:=s-0) (x:=a-x) (ha (0,x) hx)).1.2
  have h0 : 0 ≤ s-1 := (hk.decompose (t:=s-1) (x:=a-y) (ha (1,y) hy)).1.1
  have hs : s = 1 := by linarith
  subst s
  exact ⟨a,fun t x hp => ha (t,x) hp⟩

theorem sync_center (hk : Layered K) (ht : Layered T)
    (hc : HasCenter K) (hd : HasCenter T) : HasCenter (sync K T) := by
  obtain ⟨a,ha⟩ := hk.center_height hc
  obtain ⟨b,hb⟩ := ht.center_height hd
  refine ⟨(1,a,b),?_⟩
  rintro ⟨t,x,y⟩ ⟨hx,hy⟩
  exact ⟨ha _ _ hx,hb _ _ hy⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [Nontrivial E] [Nontrivial F]

theorem minimal_block_center (m : Minimal (sync K T))
    (hk : Layered K) (ht : Layered T) (hK : FiniteHull K) (hT : FiniteHull T)
    (hU : vectorSpan ℝ (cut K 0) = ⊤) (hV : vectorSpan ℝ (cut T 0) = ⊤) :
    HasCenter K := by
  have hd : dimK K < dimK (sync K T) := by
    change adim K < adim (sync K T)
    have hp : 0 < finrank ℝ F := finrank_pos
    have hs := adim_sync hk.convex ht.convex hk.both ht.both
    have hb := full_rank_of_bottom ht.both ht.both.1 hV (Subset.refl _)
    omega
  obtain ⟨x,hx⟩ := hk.both.1
  have hc := m.smaller hK ⟨(0,x),hx⟩ (sync_extends_left m.sharp hk ht) hd
  rcases hc.structure_theorem with h|h|h
  · exact h
  · exact (no_sync_product m hk ht hK hU h).elim
  have hA := sync_full_top (sync_swap m) ht hk hT hK hV hU
  exact (no_join_layers hk hK hU hA h).elim

/-- All the alternatives, including a strict drop in either block, have
been discharged by the smaller-dimensional induction in Minimal. -/
theorem minimal_sync_center (m : Minimal (sync K T))
    (hk : Layered K) (ht : Layered T) (hK : FiniteHull K) (hT : FiniteHull T)
    (hU : vectorSpan ℝ (cut K 0) = ⊤) (hV : vectorSpan ℝ (cut T 0) = ⊤) :
    HasCenter (sync K T) :=
  sync_center hk ht (minimal_block_center m hk ht hK hT hU hV)
    (minimal_block_center (sync_swap m) ht hk hT hK hV hU)

/-- A single supporting rectangle of vertices spanning a horizontal
hyperplane forces central symmetry in the minimal counterexample.
The two factors need not be indecomposable. -/
theorem rectangle_center
    {U : Set E} {V : Set F} {S : Finset (ℝ × E × F)}
    (m : Minimal (convexHull ℝ (S : Set (ℝ × E × F))))
    (hu : U.Nonempty) (hv : V.Nonempty)
    (hU : vectorSpan ℝ U = ⊤) (hV : vectorSpan ℝ V = ⊤)
    (hr : ∀ x ∈ U, ∀ y ∈ V, ((0:ℝ),x,y) ∈ vertices S)
    (h0 : ∀ p ∈ vertices S, 0 ≤ p.1)
    (h1 : ∃ p ∈ vertices S, p.1 = 1) :
    HasCenter (convexHull ℝ (S : Set (ℝ × E × F))) := by
  let P := convexHull ℝ (S : Set (ℝ × E × F))
  obtain ⟨R,W,hR,hW,hs,hK,hT,_⟩ := rectangle_descent m.sharp hu hv hU hV hr h0 h1
  have hm : Minimal (sync (projL P) (projR P)) := by rw [← hs]; exact m
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  have hL : vectorSpan ℝ (cut (projL P) 0) = ⊤ := top_unique (by
    rw [← hU]
    apply vectorSpan_mono ℝ
    exact fun z hz => ⟨y,(mem_vertices.mp (hr z hz y hy)).1⟩)
  have hRi : vectorSpan ℝ (cut (projR P) 0) = ⊤ := top_unique (by
    rw [← hV]
    apply vectorSpan_mono ℝ
    exact fun z hz => ⟨x,(mem_vertices.mp (hr x hx z hz)).1⟩)
  rw [hs]
  exact minimal_sync_center hm hK hT ⟨R,hR⟩ ⟨W,hW⟩ hL hRi

#print axioms sync_center
#print axioms minimal_block_center
#print axioms minimal_sync_center
#print axioms rectangle_center
end WinterSlices
