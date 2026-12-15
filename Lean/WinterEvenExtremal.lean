import WinterExtensionBound

/-! A sharp two-column test for the largest centered extension cost in
even dimensions. Values of the witness can be prescribed one by one. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {S F T : Finset L} {k : ℕ}

def Extremal (A : Cloud L) (S F : Finset L) (k : ℕ) : Prop :=
  ∃ u ∈ A.V, (∀ i ∈ F, |u i| ≤ 1) ∧
    ∀ v ∈ A.V, (∀ i ∈ F, v i = u i) → ∃ i ∈ S, (k : ℝ) ≤ |v i|

/-- A simplex facet and two exterior vertices on which every lifted
barycentric coordinate has opposite binary values. -/
def ComplementaryRows (A : Cloud L) (S F : Finset L) : Prop :=
  A.MaxFace F S ∧ F.card = A.rankV F ∧
    ∃ x ∈ S \ F, ∃ y ∈ S \ F, ∃ r : L → Func L, ∀ i ∈ F,
      r i ∈ A.V ∧ (∀ z ∈ S, r i z = 0 ∨ r i z = 1) ∧
      (∀ j ∈ F, r i j = if i = j then 1 else 0) ∧ r i x ≠ r i y

private theorem sum_delta {r : L → Func L}
    (hd : ∀ i ∈ T, ∀ j ∈ T, r i j = if i = j then 1 else 0) (u : Func L)
    (j : L) (hj : j ∈ T) : (∑ i ∈ T, u i • r i) j = u j := by
  rw [Finset.sum_apply]
  exact (Finset.sum_eq_single_of_mem j hj (fun i hi hn => by simp [hd i hi j hj,hn])).trans
    (by simp [hd j hj j hj])

theorem HasDeltas.eq_face (hd : A.HasDeltas S T) (h : A.Determines T F)
    (hr : A.Reached F) (hs : F ⊆ S) : T = F := by
  obtain ⟨r,hv,hb,he⟩ := hd
  refine Finset.Subset.antisymm h.sub ?_
  intro x hx
  by_contra hn
  have eval (u : Func L) (hu : u ∈ A.V) : ∑ i ∈ T, u i * r i x = u x := by
    have hw : (∑ i ∈ T, u i • r i) ∈ A.V :=
      A.V.sum_mem (fun i hi => A.V.smul_mem _ (hv i hi))
    have h' := h.eq hw hu (sum_delta he u) x hx
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h'
  have h1 := eval 1 A.unit
  simp only [Pi.one_apply,one_mul] at h1
  have ha : ∃ i ∈ T, r i x = 1 := by
    by_contra! h'
    have hz := Finset.sum_eq_zero (s := T) (f := fun i => r i x)
      (fun i hi => (hb i hi x (hs hx)).resolve_right (h' i hi))
    exact zero_ne_one (hz.symm.trans h1)
  obtain ⟨i,hi,hi'⟩ := ha
  obtain ⟨u,hu,h0,hp⟩ := A.exposed x (A.inside hr hx)
  have hh (j) (hj : j ∈ T) := hp j (A.inside hr (h.sub hj))
    (fun e => hn (e ▸ hj))
  have hn' : 0 < ∑ j ∈ T, u j * r j x := by
    apply Finset.sum_pos'
    · intro j hj
      refine mul_nonneg (hh j hj).le ?_
      rcases hb j hj x (hs hx) with e|e <;> simp [e]
    exact ⟨i,hi,by simpa [hi'] using hh i hi⟩
  exact hn'.ne' ((eval u hu).trans h0)

theorem Extremal.card_lower (h : A.Extremal S F k) (ht : A.TwoLevel S)
    (hf : A.Ex F S) (hk : 2 ≤ k) (hh : A.Hits S F T) : 2*k ≤ T.card := by
  by_contra! hn
  obtain ⟨u,hu,he,hbad⟩ := h
  let f := (1/2:ℝ) • (u+1)
  have hfv : f ∈ A.V := A.V.smul_mem _ (A.V.add_mem hu A.unit)
  have hfe : Effect F f := by
    intro i hi
    change 0 ≤ 1 / 2 * (u i + 1) ∧ 1 / 2 * (u i + 1) ≤ 1
    obtain ⟨ha,hb⟩ := abs_le.mp (he i hi)
    constructor <;> linarith
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (T.card : ℝ) < 2*k := by exact_mod_cast hn
  obtain ⟨v,hv,heq,hb⟩ := hh.centered ht hf hfv hfe
    (k := (k:ℝ)-1/2) (by linarith) (by
      have hle : (T.card:ℝ) + 1 ≤ 2*k := by exact_mod_cast hn
      linarith)
  obtain ⟨i,hi,hi'⟩ := hbad v hv (fun j hj => by rw [heq j hj]; simp [f]; ring)
  linarith [hb i hi]

private theorem extremal_width (ht : A.TwoLevel S) (hf : A.MaxFace F S) (hk : 2 ≤ k)
    {u : Func L} (hu : u ∈ A.V) (he : ∀ i ∈ F, |u i| ≤ 1)
    (hbad : ∀ v ∈ A.V, (∀ i ∈ F, v i = u i) → ∃ i ∈ S, (k : ℝ) ≤ |v i|) :
    ∃ x ∈ S \ F, ∃ y ∈ S \ F, 2*(k:ℝ) ≤ u x - u y := by
  have hn := Finset.sdiff_nonempty.mpr hf.2.1.2
  obtain ⟨x,hx,hmax⟩ := (S \ F).exists_max_image u hn
  obtain ⟨y,hy,hmin⟩ := (S \ F).exists_min_image u hn
  obtain ⟨g,hg,h0,h1⟩ := ht hf
  obtain ⟨i,hi,hi'⟩ := hbad (u - ((u x+u y)/2) • g)
    (A.V.sub_mem hu (A.V.smul_mem _ hg)) (fun j hj => by simp [h0 _ hj])
  refine ⟨x,hx,y,hy,?_⟩
  by_cases hif : i ∈ F
  · simp [h0 _ hif] at hi'
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith [he i hif]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h1 _ hi hif,mul_one] at hi'
  have hm : i ∈ S \ F := Finset.mem_sdiff.mpr ⟨hi,hif⟩
  rcases le_abs.mp hi' with e|e <;> linarith [hmin _ hm,hmax _ hm]

theorem Extremal.rows (h : A.Extremal S F k) (ht : A.TwoLevel S) (hr : A.Reached S)
    (hf : A.Ex F S) (hk : 2 ≤ k) (hdim : A.rankV S = 2*k+1) :
    A.ComplementaryRows S F := by
  have hne : ¬ S ⊆ F := by
    intro hs
    obtain ⟨u,hu,he,hbad⟩ := h
    obtain ⟨i,hi,hk'⟩ := hbad u hu (fun _ _ => rfl)
    have hk'' : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith [he i (hs hi)]
  have hr' := reached_of_ex hr hf
  obtain ⟨T,hT⟩ := determining_set hr' hf.2.1
  have hle := h.card_lower ht hf hk (hT.hits hf.1)
  have hsize := hT.size
  have hlt := hf.rank_strict hne
  have hfac : A.MaxFace F S := by
    obtain ⟨J,hJ,hs⟩ := A.over hf ⟨hf.1,hne⟩
    suffices F = J by rwa [this]
    have hj := rank_facet hJ
    exact Finset.Subset.antisymm hs (by_contra fun hn => by
      have := (hf.restrict hs hJ.1.1).rank_strict hn
      omega)
  have hdel : A.HasDeltas S T := by
    rcases hT.alternative hf.1 with ⟨B,hb,hb'⟩|hd
    · have := h.card_lower ht hf hk hb
      omega
    exact hd
  obtain rfl := hdel.eq_face hT hr' hf.1
  obtain ⟨r,hv,hb,hd⟩ := hdel
  obtain ⟨u,hu,he,hbad⟩ := h
  obtain ⟨x,hx,y,hy,hxy⟩ := extremal_width ht hfac hk hu he hbad
  let v := ∑ i ∈ T, u i • r i
  have hv' : v ∈ A.V := A.V.sum_mem (fun i hi => A.V.smul_mem _ (hv i hi))
  obtain ⟨hx',hx''⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy',hy''⟩ := Finset.mem_sdiff.mp hy
  have hdiff := ht.equal_diff hfac hx' hx'' hy' hy'' hv' hu (sum_delta hd u)
  let a (i : L) := u i * r i x - u i * r i y
  have hs : ∑ i ∈ T, a i = u x - u y := by
    simpa only [v,a,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_sub_distrib] using hdiff
  have hbound (i) (hi : i ∈ T) : a i ≤ 1 := by
    obtain ⟨p,q⟩ := abs_le.mp (he i hi)
    unfold a
    rcases hb i hi x hx' with e|e <;> rcases hb i hi y hy' with f|f <;>
      rw [e,f] <;> linarith
  have heq : ∑ i ∈ T, a i = ∑ _i ∈ T, (1:ℝ) := by
    apply le_antisymm (Finset.sum_le_sum hbound)
    rw [hs,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact le_trans (by exact_mod_cast (show T.card ≤ 2*k by omega)) hxy
  refine ⟨hfac,hsize,x,hx,y,hy,r,fun i hi =>
    ⟨hv i hi,hb i hi,hd i hi,fun e => ?_⟩⟩
  have ha := (Finset.sum_eq_sum_iff_of_le hbound).mp heq i hi
  simp [a,e] at ha

theorem ComplementaryRows.extremal (h : A.ComplementaryRows S F)
    (ht : A.TwoLevel S) (hdim : A.rankV S = 2*k+1) : A.Extremal S F k := by
  obtain ⟨hf,hsize,x,hx,y,hy,r,hr⟩ := h
  obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
  let a (i : L) := r i x - r i y
  have ha (i) (hi : i ∈ F) : a i = 1 ∨ a i = -1 := by
    obtain ⟨_,hb,_,hn⟩ := hr i hi
    unfold a
    rcases hb x hx with e|e <;> rcases hb y hy with f|f <;> grind
  let u := ∑ i ∈ F, a i • r i
  have hu : u ∈ A.V := A.V.sum_mem (fun i hi => A.V.smul_mem _ (hr i hi).1)
  refine ⟨u,hu,?_,?_⟩
  · intro i hi
    have e : u i = a i := sum_delta (fun j hj => (hr j hj).2.2.1) a i hi
    rcases ha i hi with p|p <;> simp [e,p]
  intro v hv he
  have hd : v x - v y = 2*(k:ℝ) := by
    rw [ht.equal_diff hf hx hxf hy hyf hv hu he]
    simp only [u,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← Finset.sum_sub_distrib]
    calc
      _ = ∑ _i ∈ F, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← mul_sub]
        change a i * a i = 1
        rcases ha i hi with e|e <;> rw [e] <;> norm_num
      _ = _ := by
        have := rank_facet hf
        rw [Finset.sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast (show F.card = 2*k by omega)
  by_cases h : (k:ℝ) ≤ |v x|
  · exact ⟨x,hx,h⟩
  exact ⟨y,hy,by linarith [le_abs_self (v x),neg_le_abs (v y)]⟩

theorem extremal_iff_rows (ht : A.TwoLevel S) (hr : A.Reached S)
    (hf : A.Ex F S) (hk : 2 ≤ k) (hdim : A.rankV S = 2*k+1) :
    A.Extremal S F k ↔ A.ComplementaryRows S F :=
  ⟨fun h => h.rows ht hr hf hk hdim,fun h => h.extremal ht hdim⟩

#print axioms extremal_iff_rows
end Winter.Cloud
