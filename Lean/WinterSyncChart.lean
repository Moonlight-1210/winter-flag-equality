import WinterProductChart
import WinterSyncCenter

/-! A single common change of height acts simultaneously on both
projection bodies. No choice of a Euclidean norm on a product is needed. -/
noncomputable section
open Set Module WinterSlices
namespace Winter
universe u
variable {E F G H : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {K : Set (ℝ × E)} {T : Set (ℝ × F)}

theorem sync_image (a : ℝ ≃ᵃ[ℝ] ℝ) (f : E ≃ᵃ[ℝ] G) (g : F ≃ᵃ[ℝ] H) :
    (a.prodCongr (f.prodCongr g)) '' sync K T =
      sync ((a.prodCongr f) '' K) ((a.prodCongr g) '' T) := by
  ext ⟨t,x,y⟩
  constructor
  · rintro ⟨⟨s,v,w⟩,⟨hv,hw⟩,he⟩
    change (a s,f v,g w) = (t,x,y) at he
    obtain ⟨rfl,rfl,rfl⟩ := (by simpa using he : a s = t ∧ f v = x ∧ g w = y)
    exact ⟨⟨(s,v),hv,rfl⟩,⟨(s,w),hw,rfl⟩⟩
  rintro ⟨⟨⟨s,v⟩,hv,he⟩,⟨⟨r,w⟩,hw,he'⟩⟩
  change (a s,f v) = (t,x) at he
  change (a r,g w) = (t,y) at he'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨hr,rfl⟩ := Prod.mk.inj he'
  obtain rfl := a.injective hr
  exact ⟨(_,v,w),⟨hv,hw⟩,rfl⟩

/-- Each projection is smaller, central, and a non-product Hanner face. -/
def CenterBlock (K : Set (ℝ × E)) : Prop :=
  Layered K ∧ HasCenter K ∧ HannerFace K ∧ ¬ ProductShape K ∧
    vectorSpan ℝ (cut K 0) = ⊤

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [Nontrivial E] [Nontrivial F]

theorem rectangle_blocks {U : Set E} {V : Set F} {S : Finset (ℝ × E × F)}
    (m : Minimal (convexHull ℝ (S : Set (ℝ × E × F)))) (rect : Rectangle S U V) :
    ∃ (K : Set (ℝ × E)) (T : Set (ℝ × F)),
      Minimal (sync K T) ∧ CenterBlock K ∧ CenterBlock T := by
  obtain ⟨hu,hv,hU,hV,hr,h0,h1⟩ := rect
  let P := convexHull ℝ (S : Set (ℝ × E × F))
  obtain ⟨R,W,hR,hW,hs,hK,hT,hke,hte,hdk,hdt⟩ :=
    rectangle_descent m.sharp hu hv hU hV hr h0 h1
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
  obtain ⟨u,hu'⟩ := hK.both.1
  obtain ⟨v,hv'⟩ := hT.both.1
  have hk : FiniteHull (projL P) := ⟨R,hR⟩
  have ht : FiniteHull (projR P) := ⟨W,hW⟩
  exact ⟨_,_,hm,⟨hK,minimal_block_center hm hK hT hk ht hL hRi,
      m.smaller hk ⟨(0,u),hu'⟩ hke hdk,no_sync_product hm hK hT hk hL,hL⟩,
      ⟨hT,minimal_block_center (sync_swap hm) hT hK ht hk hRi hL,
      m.smaller ht ⟨(0,v),hv'⟩ hte hdt,no_sync_product (sync_swap hm) hT hK ht hRi,hRi⟩⟩

#print axioms sync_image
#print axioms rectangle_blocks
end Winter
