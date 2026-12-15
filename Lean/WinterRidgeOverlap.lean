import WinterTopJoin

/-! Two overlapping positive supports on a facet, with adjacent
zero facets, force a common zero on the opposite level. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F T J : Finset L} {r s : Func L}

theorem proportional_to (h : A.MaxFace T F) (hr : r ∈ A.V)
    (h0 : ∀ j ∈ T, r j = 0) (hn : ∃ j ∈ F, r j ≠ 0)
    (hs : s ∈ A.V) (he : ∀ j ∈ T, s j = 0) :
    ∃ c : ℝ, ∀ j ∈ F, s j = c * r j := by
  obtain ⟨a,ha⟩ := A.proportional h hr h0
  obtain ⟨b,hb⟩ := A.proportional h hs he
  obtain ⟨j,hj,hn⟩ := hn
  have hne : a ≠ 0 := by
    intro hh
    exact hn (by rw [ha _ hj,hh,zero_mul])
  exact ⟨b/a,fun i hi => by rw [ha i hi,hb i hi,← mul_assoc,div_mul_cancel₀ b hne]⟩

theorem TwoLevel.ridge_overlap (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hr : A.Coord S r) (hs : A.Coord S s)
    (hT : A.MaxFace T F) (hJ : A.MaxFace J T)
    (hr0 : ∀ j ∈ T, r j = 0) (hs0 : ∀ j ∈ J, s j = 0)
    (hs1 : ∃ j ∈ T, s j = 1) (hp : ∃ i ∈ F, r i = 1 ∧ s i = 1)
    (hx : ∃ x ∈ S \ F, r x = 0) (hy : ∃ y ∈ S \ F, s y = 0) :
    ∃ z ∈ S \ F, r z = 0 ∧ s z = 0 := by
  by_contra! hn
  obtain ⟨x,hx,ex⟩ := hx
  obtain ⟨y,hy,ey⟩ := hy
  obtain ⟨i,hi,ir,is'⟩ := hp
  obtain ⟨j,hj,sj⟩ := hs1
  obtain ⟨t,ht',ht0,ht1⟩ := ht hf
  let w := r+s-t
  have hw := A.V.sub_mem (A.V.add_mem hr.1 hs.1) ht'
  have hp (z) (hz : z ∈ S) : 0 ≤ w z := by
    change 0 ≤ r z + s z - t z
    by_cases he : z ∈ F
    · rw [ht0 z he,sub_zero]
      exact add_nonneg (hr.effect z hz).1 (hs.effect z hz).1
    rw [ht1 z hz he]
    rcases hr.2 z hz with e|e
    · rw [e,(hs.2 z hz).resolve_left (hn z (Finset.mem_sdiff.mpr ⟨hz,he⟩) e)]
      norm_num
    linarith [(hs.effect z hz).1]
  have sx := (hs.2 x (Finset.mem_sdiff.mp hx).1).resolve_left (hn x hx ex)
  have ry := (hr.2 y (Finset.mem_sdiff.mp hy).1).resolve_left (fun e => hn y hy e ey)
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  have wx : w x = 0 := by simp [w,ex,sx,ht1 _ hx hxf]
  have wy : w y = 0 := by simp [w,ey,ry,ht1 _ hy hyf]
  have hex := A.zeros hw hp hx wx
  obtain ⟨G,hg,hsub,hni⟩ := hex.over_avoiding (hf.1.1 hi) (fun h => by
    have hw' : w i = 0 := (Finset.mem_filter.mp h).2
    norm_num [w,ir,is',ht0 _ hi] at hw')
  obtain ⟨g,hg',g0,g1⟩ := ht hg
  have gx := g0 x (hsub (Finset.mem_filter.mpr ⟨hx,wx⟩))
  have gy := g0 y (hsub (Finset.mem_filter.mpr ⟨hy,wy⟩))
  have gi := g1 i (hf.1.1 hi) hni
  have gz (z) (hz : z ∈ J) : g z = 0 := by
    have hzt := hJ.1.1 hz
    have hzf := hT.1.1 hzt
    apply g0 _ (hsub (Finset.mem_filter.mpr ⟨hf.1.1 hzf,?_⟩))
    simp [hr0 _ hzt,hs0 _ hz,ht0 _ hzf]
  obtain ⟨b,hb⟩ := proportional_to hJ hs.1 hs0 ⟨j,hj,by simp [sj]⟩ hg' gz
  have he (z) (hz : z ∈ T) : (g - b • s) z = 0 := by simp [hb z hz]
  obtain ⟨a,ha⟩ := proportional_to hT hr.1 hr0 ⟨i,hi,by simp [ir]⟩
    (A.V.sub_mem hg' (A.V.smul_mem b hs.1)) he
  have hspan (z) (hz : z ∈ F) : g z = (a • r + b • s) z := by
    have e := ha z hz
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul] at e ⊢
    linarith
  have heq := ht.equal_diff hf hx hxf hy hyf hg'
    (A.V.add_mem (A.V.smul_mem a hr.1) (A.V.smul_mem b hs.1)) hspan
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,gx,gy,ex,sx,ry,ey] at heq
  have ei := ha i hi
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,gi,ir,is'] at ei
  have ej := hb j hj
  rw [sj] at ej
  by_cases h : j ∈ G
  · linarith [g0 j h]
  linarith [g1 j (hf.1.1 (hT.1.1 hj)) h]

#print axioms proportional_to
#print axioms TwoLevel.ridge_overlap
end Winter.Cloud
