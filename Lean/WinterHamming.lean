import WinterExtensionBound

/-! The exact centered extension threshold of a facet with binary
barycentric lifts, expressed as a diameter of binary columns. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud
variable {L : Type*} {A : Cloud L} {F S : Finset L} {r : L → Func L}

def LiftBound (A : Cloud L) (S F : Finset L) (a : ℝ) : Prop :=
  ∀ u ∈ A.V, (∀ i ∈ F, |u i| ≤ 1) →
    ∃ v ∈ A.V, (∀ i ∈ F, v i = u i) ∧ ∀ i ∈ S, |v i| ≤ a

def BinaryBarycentric (A : Cloud L) (S F : Finset L) (r : L → Func L) : Prop :=
  ∀ i ∈ F, r i ∈ A.V ∧ (∀ z ∈ S, r i z = 0 ∨ r i z = 1) ∧
    ∀ j ∈ F, r i j = if i = j then 1 else 0

def columnDist (F : Finset L) (r : L → Func L) (x y : L) : ℕ :=
  (F.filter fun i => r i x ≠ r i y).card

theorem TwoLevel.barycentric (ht : A.TwoLevel S) (hf : A.Ex F S)
    (hs : F.card = A.rankV F) : ∃ r, A.BinaryBarycentric S F r := by
  have htop : A.Space F = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,Fintype.card_coe]
    exact hs.symm
  have aux (i) (hi : i ∈ F) : ∃ v ∈ A.V, (∀ z ∈ S, v z = 0 ∨ v z = 1) ∧
      ∀ j ∈ F, v j = if i = j then 1 else 0 := by
    by_cases h : (F.erase i).Nonempty
    · let d (z : F) : ℝ := if i = z.val then 1 else 0
      have hd : d ∈ A.Space F := by rw [htop]; exact Submodule.mem_top
      obtain ⟨u,hu⟩ := hd
      have e (j) (hj : j ∈ F) : u.val j = if i = j then 1 else 0 :=
        congrFun hu ⟨j,hj⟩
      have cut : A.Ex (F.erase i) F := by
        refine ⟨Finset.erase_subset _ _,h,u.val,u.property,?_,?_⟩
        · intro j hj
          obtain ⟨hn,hj'⟩ := Finset.mem_erase.mp hj
          rw [e j hj',if_neg hn.symm]
        intro j hj hn
        have eq : i = j := by_contra fun ne => hn (Finset.mem_erase.mpr ⟨Ne.symm ne,hj⟩)
        rw [e _ hj,if_pos eq]
        exact zero_lt_one
      have hmax : A.MaxFace (F.erase i) F := by
        refine ⟨cut,Finset.erase_ssubset hi,?_⟩
        intro G hg hl hs j hj
        refine Finset.mem_erase.mpr ⟨?_,hg.1 hj⟩
        intro he
        apply hs.2
        intro k hk
        by_cases he' : k = i
        · rwa [he',← he]
        exact hl (Finset.mem_erase.mpr ⟨he',hk⟩)
      obtain ⟨v,hv,h0,h1,hb⟩ := ht.lift hf hmax
      refine ⟨v,hv,hb,?_⟩
      intro j hj
      split
      · rename_i he
        exact h1 j hj (fun hm => (Finset.mem_erase.mp hm).1 he.symm)
      rename_i he
      exact h0 j (Finset.mem_erase.mpr ⟨Ne.symm he,hj⟩)
    refine ⟨1,A.unit,fun z _ => Or.inr rfl,?_⟩
    intro j hj
    have he : i = j := by_contra fun e => h ⟨j,Finset.mem_erase.mpr ⟨Ne.symm e,hj⟩⟩
    simp [he]
  choose! r hr hb hd using aux
  exact ⟨r,fun i hi => ⟨hr i hi,hb i hi,hd i hi⟩⟩

private theorem interpolation (h : A.BinaryBarycentric S F r) (u : Func L) :
    (∑ i ∈ F, u i • r i) ∈ A.V ∧ ∀ j ∈ F, (∑ i ∈ F, u i • r i) j = u j := by
  refine ⟨A.V.sum_mem (fun i hi => A.V.smul_mem _ (h i hi).1),?_⟩
  intro j hj
  rw [Finset.sum_apply]
  exact (Finset.sum_eq_single_of_mem j hj
    (fun i hi hn => by simp [(h i hi).2.2 j hj,hn])).trans (by simp [(h j hj).2.2 j hj])

private theorem colSum (F : Finset L) (r : L → Func L) (x y : L) :
    ∑ i ∈ F, (if r i x ≠ r i y then (1:ℝ) else 0) = (columnDist F r x y : ℝ) := by
  rw [← Finset.sum_filter]
  simp [columnDist]

theorem liftBound_iff_columns (ht : A.TwoLevel S) (hf : A.MaxFace F S)
    (h : A.BinaryBarycentric S F r) (a : ℝ) :
    A.LiftBound S F a ↔ 1 ≤ a ∧
      ∀ x ∈ S \ F, ∀ y ∈ S \ F, (columnDist F r x y : ℝ) ≤ 2*a := by
  constructor
  · intro hB
    constructor
    · obtain ⟨v,_,he,hb⟩ := hB 1 A.unit (fun _ _ => by simp)
      obtain ⟨i,hi⟩ := hf.1.2.1
      simpa [he _ hi] using hb _ (hf.1.1 hi)
    intro x hx y hy
    obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
    let c (i) := r i x - r i y
    let u := ∑ i ∈ F, c i • r i
    obtain ⟨hu,he⟩ := interpolation h c
    have hs : ∀ i ∈ F, |u i| ≤ 1 := by
      intro i hi
      obtain ⟨_,hb,_⟩ := h i hi
      unfold u
      rw [he i hi]
      unfold c
      rcases hb x hx with e|e <;> rcases hb y hy with f|f <;> norm_num [e,f]
    obtain ⟨v,hv,he',hb⟩ := hB u hu hs
    have e : v x - v y = (columnDist F r x y : ℝ) := by
      rw [ht.equal_diff hf hx hxf hy hyf hv hu he',← colSum]
      simp only [c,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨_,hc,_⟩ := h i hi
      rcases hc x hx with p|p <;> rcases hc y hy with q|q <;> norm_num [p,q]
    linarith [(abs_le.mp (hb x hx)).2,(abs_le.mp (hb y hy)).1]
  rintro ⟨ha,hcol⟩ u hu hb
  have hn := Finset.sdiff_nonempty.mpr hf.2.1.2
  obtain ⟨x,hx,hmax⟩ := (S \ F).exists_max_image u hn
  obtain ⟨y,hy,hmin⟩ := (S \ F).exists_min_image u hn
  have hw : u x - u y ≤ 2*a := by
    refine le_trans ?_ (hcol x hx y hy)
    obtain ⟨hx,hxf⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hy,hyf⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hv,he⟩ := interpolation h u
    rw [← ht.equal_diff hf hx hxf hy hyf hv hu he,← colSum]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨_,hc,_⟩ := h i hi
    obtain ⟨p,q⟩ := abs_le.mp (hb i hi)
    rcases hc x hx with e|e <;> rcases hc y hy with f|f <;> norm_num [e,f] <;> linarith
  obtain ⟨g,hg,h0,h1⟩ := ht hf
  refine ⟨u - ((u x + u y)/2) • g,A.V.sub_mem hu (A.V.smul_mem _ hg),
    fun i hi => by simp [h0 i hi],?_⟩
  intro i hi
  by_cases hif : i ∈ F
  · simpa [h0 i hif] using (hb i hif).trans ha
  have hi' := Finset.mem_sdiff.mpr ⟨hi,hif⟩
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h1 _ hi hif,mul_one,abs_le]
  constructor <;> linarith [hmin i hi',hmax i hi']

#print axioms TwoLevel.barycentric
#print axioms liftBound_iff_columns
end Winter.Cloud
