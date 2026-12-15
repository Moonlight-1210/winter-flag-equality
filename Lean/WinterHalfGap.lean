import WinterEvenExtremal

/-! Quantitative isolation of the even-dimensional maximum. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F : Finset L} {k : ℕ}

private theorem opposite_width (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (hc : F.card = A.rankV F) (hd : A.HasDeltas S F) (hn : ¬ A.ComplementaryRows S F)
    {x y : L} (hx : x ∈ S \ F) (hy : y ∈ S \ F) {u : Func L}
    (hu : u ∈ A.V) (hb : ∀ i ∈ F, |u i| ≤ 1) :
    u x - u y ≤ (F.card : ℝ) - 1 := by
  obtain ⟨r,hr,hbin,hδ⟩ := hd
  obtain ⟨i,hi,hxy⟩ : ∃ i ∈ F, r i x = r i y := by
    by_contra! h
    exact hn ⟨hf,hc,x,hx,y,hy,r,fun j hj => ⟨hr j hj,hbin j hj,hδ j hj,h j hj⟩⟩
  let v := ∑ j ∈ F, u j • r j
  have hv : v ∈ A.V := A.V.sum_mem (fun j hj => A.V.smul_mem _ (hr j hj))
  have heq (z) (hz : z ∈ F) : v z = u z := by
    unfold v
    rw [Finset.sum_apply]
    exact (Finset.sum_eq_single_of_mem z hz
      (fun j hj hn => by simp [hδ j hj z hz,hn])).trans (by simp [hδ z hz z hz])
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  rw [← ht.equal_diff hf hx hxf hy hyf hv hu heq]
  simp only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← Finset.sum_sub_distrib]
  rw [← Finset.sum_erase_add _ _ hi,hxy,sub_self,add_zero]
  calc
    _ ≤ ∑ _j ∈ F.erase i, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := (Finset.mem_erase.mp hj).2
      obtain ⟨ha,hb'⟩ := abs_le.mp (hb j hj')
      rcases hbin j hj' x hx with e|e <;> rcases hbin j hj' y hy with f|f <;>
        rw [e,f] <;> linarith
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.card_erase_add_one hi]
      simp

/-- With no complementary columns every input extends with a half-unit
to spare. This estimate is uniform in the dimension and the number of faces. -/
theorem TwoLevel.half_gap (ht : A.TwoLevel S) (hr : A.Reached S)
    (hf : A.Ex F S) (hk : 2 ≤ k) (hdim : A.rankV S = 2*k+1)
    (hn : ¬ A.ComplementaryRows S F)
    {u : Func L} (hu : u ∈ A.V) (he : ∀ i ∈ F, |u i| ≤ 1) :
    ∃ v ∈ A.V, (∀ i ∈ F, v i = u i) ∧ ∀ i ∈ S, |v i| ≤ (k:ℝ) - 1/2 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ha : (1:ℝ) ≤ k - 1/2 := by linarith
  by_cases hs : S ⊆ F
  · exact ⟨u,hu,fun _ _ => rfl,fun i hi => (he _ (hs hi)).trans ha⟩
  have help {B} (hb : A.Hits S F B) (hc : B.card < 2*k) :
      ∃ v ∈ A.V, (∀ i ∈ F, v i = u i) ∧ ∀ i ∈ S, |v i| ≤ (k:ℝ) - 1/2 := by
    let f := (1/2:ℝ) • (u+1)
    have hfv : f ∈ A.V := A.V.smul_mem _ (A.V.add_mem hu A.unit)
    have hfe : Effect F f := by
      intro i hi
      change 0 ≤ 1 / 2 * (u i + 1) ∧ 1 / 2 * (u i + 1) ≤ 1
      obtain ⟨ha,hb⟩ := abs_le.mp (he i hi)
      constructor <;> linarith
    have hle : (B.card:ℝ) + 1 ≤ 2*k := by exact_mod_cast hc
    obtain ⟨v,hv,heq,hb'⟩ := hb.centered ht hf hfv hfe ha (by linarith)
    exact ⟨v,hv,fun i hi => by rw [heq i hi]; simp [f]; ring,hb'⟩
  have hr' := reached_of_ex hr hf
  obtain ⟨T,hT⟩ := determining_set hr' hf.2.1
  have hs' := hT.size
  have hlt := hf.rank_strict hs
  by_cases hcard : T.card < 2*k
  · exact help (hT.hits hf.1) hcard
  have hfac : A.MaxFace F S := by
    obtain ⟨J,hJ,hs⟩ := A.over hf ⟨hf.1,hs⟩
    suffices F = J by rwa [this]
    have hj := rank_facet hJ
    exact Finset.Subset.antisymm hs (by_contra fun hn => by
      have := (hf.restrict hs hJ.1.1).rank_strict hn
      omega)
  rcases hT.alternative hf.1 with ⟨B,hb,hb'⟩|hd
  · exact help hb (by omega)
  obtain rfl := hd.eq_face hT hr' hf.1
  have hm := Finset.sdiff_nonempty.mpr hfac.2.1.2
  obtain ⟨x,hx,hmax⟩ := (S \ T).exists_max_image u hm
  obtain ⟨y,hy,hmin⟩ := (S \ T).exists_min_image u hm
  obtain ⟨g,hg,h0,h1⟩ := ht hfac
  have hw := opposite_width ht hfac hs' hd hn hx hy hu he
  have hc : (T.card:ℝ) ≤ 2*k := by exact_mod_cast (show T.card ≤ 2*k by omega)
  refine ⟨u - ((u x+u y)/2) • g,A.V.sub_mem hu (A.V.smul_mem _ hg),
    fun j hj => by simp [h0 _ hj],?_⟩
  intro i hi
  by_cases hif : i ∈ T
  · simpa [h0 _ hif] using (he i hif).trans ha
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h1 _ hi hif,mul_one,abs_le]
  have hi' := Finset.mem_sdiff.mpr ⟨hi,hif⟩
  constructor <;> linarith [hmin i hi',hmax i hi']

/-- A dichotomy for every face, expressed without any optimization or
limit over operators. -/
theorem TwoLevel.even_dichotomy (ht : A.TwoLevel S) (hr : A.Reached S)
    (hf : A.Ex F S) (hk : 2 ≤ k) (hdim : A.rankV S = 2*k+1) :
    (A.ComplementaryRows S F ∧ A.Extremal S F k) ∨
      (∀ u ∈ A.V, (∀ i ∈ F, |u i| ≤ 1) →
        ∃ v ∈ A.V, (∀ i ∈ F, v i = u i) ∧ ∀ i ∈ S, |v i| ≤ (k:ℝ) - 1/2) := by
  by_cases hn : A.ComplementaryRows S F
  · exact .inl ⟨hn,hn.extremal ht hdim⟩
  exact .inr (fun _ hu he => ht.half_gap hr hf hk hdim hn hu he)

#print axioms TwoLevel.half_gap
#print axioms TwoLevel.even_dichotomy
end Winter.Cloud
