import WinterSimplexCounts

/-! Every proper face misses each block. Linear interpolation of arbitrary
data on such a face is possible with a freely chosen common block sum. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Cloud.StarData
variable {L : Type*} {A : Cloud L} {S F G : Finset L} {x y i : L}
variable (D : StarData A S F)

theorem block_card (hx : x ∈ S \ F) : (D.block x).card = (D.group x).card + 1 := by
  rw [D.block_eq hx,Finset.card_insert_of_notMem]
  exact fun h => (Finset.mem_sdiff.mp hx).2 (D.group_sub x h)

theorem same_card (hx : x ∈ S \ F) (hy : y ∈ S \ F) :
    (D.block x).card = (D.block y).card := by
  rw [D.block_card hx,D.block_card hy,D.equal_size hx hy]

theorem same_sum (hx : x ∈ S \ F) (hy : y ∈ S \ F) {u : Func L} (hu : u ∈ A.V) :
    ∑ i ∈ D.block x, u i = ∑ i ∈ D.block y, u i := by
  rw [D.block_sum hx,D.block_sum hy,D.common_sum hx hy hu]

def kept (G : Finset L) (x : L) : ℝ := (D.block x ∩ G).card
def missing (G : Finset L) (x : L) : ℝ := (D.block x \ G).card

theorem total (G : Finset L) (x : L) :
    D.missing G x + D.kept G x = (D.block x).card := by
  unfold missing kept
  exact_mod_cast Finset.card_sdiff_add_card_inter _ _

theorem misses (he : A.Ex G S) (hp : G ⊂ S) (hx : x ∈ S \ F) : 0 < D.missing G x := by
  obtain ⟨J,hj,hg⟩ := A.over he hp
  have h : 0 < (D.block x \ J).card := by rw [(D.facet_structure hj).2 x hx]; norm_num
  have hs : D.block x \ J ⊆ D.block x \ G := fun _ hi =>
    let ⟨a,b⟩ := Finset.mem_sdiff.mp hi
    Finset.mem_sdiff.mpr ⟨a,fun h => b (hg h)⟩
  unfold missing
  exact_mod_cast h.trans_le (Finset.card_le_card hs)

theorem proper_iff :
    A.Ex G S ∧ G ⊂ S ↔ G ⊆ S ∧ G.Nonempty ∧ ∀ x ∈ S \ F, 0 < D.missing G x := by
  refine ⟨fun ⟨he,hp⟩ => ⟨he.1,he.2.1,fun _ hx => D.misses he hp hx⟩,?_⟩
  rintro ⟨hs,hn,hm⟩
  let u : Func L := fun i => if i ∈ G then 0 else (D.missing G (D.owner i))⁻¹
  have e (x) (hx : x ∈ S \ F) : ∑ i ∈ D.block x, u i = 1 := by
    rw [← Finset.sum_inter_add_sum_sdiff _ G,Finset.sum_eq_zero
      (fun i hi => if_pos (Finset.mem_inter.mp hi).2 : ∀ i ∈ D.block x ∩ G, u i = 0),
      zero_add]
    have ht (i) (hi : i ∈ D.block x \ G) : u i = (D.missing G x)⁻¹ := by
      obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hi
      simp only [u,if_neg hb,(Finset.mem_filter.mp ha).2]
    rw [Finset.sum_congr rfl ht,Finset.sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (hm x hx).ne'
  obtain ⟨v,hv,ev⟩ := D.interpolate (u := u) fun x hx y hy => (e x hx).trans (e y hy).symm
  refine ⟨⟨hs,hn,v,hv,?_,?_⟩,hs,?_⟩
  · intro i hi
    rw [ev _ (hs hi)]
    exact if_pos hi
  · intro i hi hg
    rw [ev _ hi]
    simp only [u,if_neg hg]
    exact inv_pos.mpr (hm _ (D.owner_top hi))
  intro hall
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr D.star.facet.2.1.2
  have h := hm x hx
  have hb : D.block x ⊆ G := fun _ hi => hall (Finset.mem_filter.mp hi).1
  simp [missing,Finset.sdiff_eq_empty_iff_subset.mpr hb] at h

def entry (G : Finset L) (i : L) : (G → ℝ) →ₗ[ℝ] ℝ :=
  if h : i ∈ G then LinearMap.proj (φ := fun _ : G => ℝ) ⟨i,h⟩ else 0

theorem entry_apply (u : G → ℝ) (hi : i ∈ G) : entry G i u = u ⟨i,hi⟩ := by
  rw [entry,dif_pos hi]
  rfl

def prescribed (G : Finset L) (x : L) : (G → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i ∈ D.block x ∩ G, entry G i

theorem prescribed_const (u : G → ℝ) (x : L) (c : ℝ)
    (h : ∀ i : G, D.owner i = x → u i = c) :
    D.prescribed G x u = D.kept G x * c := by
  have e (i) (hi : i ∈ D.block x ∩ G) : entry G i u = c := by
    obtain ⟨hb,hg⟩ := Finset.mem_inter.mp hi
    rw [entry_apply _ hg]
    exact h _ (Finset.mem_filter.mp hb).2
  rw [prescribed,LinearMap.sum_apply,Finset.sum_congr rfl e,Finset.sum_const,nsmul_eq_mul]
  rfl

def fill (s : (G → ℝ) →ₗ[ℝ] ℝ) : (G → ℝ) →ₗ[ℝ] Func L :=
  LinearMap.pi fun i => if i ∈ G then entry G i else
    (D.missing G (D.owner i))⁻¹ • (s - D.prescribed G (D.owner i))

theorem fill_kept (s : (G → ℝ) →ₗ[ℝ] ℝ) (u : G → ℝ) (hi : i ∈ G) :
    D.fill s u i = entry G i u := by
  simp only [fill,LinearMap.pi_apply,if_pos hi]

theorem fill_missing (s : (G → ℝ) →ₗ[ℝ] ℝ) (u : G → ℝ) (hi : i ∈ D.block x \ G) :
    D.fill s u i = (s u - D.prescribed G x u) / D.missing G x := by
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hi
  simp only [fill,LinearMap.pi_apply,if_neg hb,(Finset.mem_filter.mp ha).2,
    LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,div_eq_inv_mul]

theorem fill_sum (he : A.Ex G S) (hp : G ⊂ S) (hx : x ∈ S \ F)
    (s : (G → ℝ) →ₗ[ℝ] ℝ) (u : G → ℝ) : ∑ i ∈ D.block x, D.fill s u i = s u := by
  have e : ∑ i ∈ D.block x ∩ G, D.fill s u i = D.prescribed G x u := by
    rw [prescribed,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i hi => D.fill_kept s u (Finset.mem_inter.mp hi).2
  rw [← Finset.sum_inter_add_sum_sdiff _ G,e,
    Finset.sum_congr rfl (fun i hi => D.fill_missing (x := x) s u hi),
    Finset.sum_const,nsmul_eq_mul]
  change D.prescribed G x u + D.missing G x * _ = _
  rw [mul_div_cancel₀ _ (D.misses he hp hx).ne',add_sub_cancel]

theorem complete (he : A.Ex G S) (hp : G ⊂ S) (s : (G → ℝ) →ₗ[ℝ] ℝ) :
    ∃ R : (G → ℝ) →ₗ[ℝ] Func L, (∀ u, R u ∈ A.V) ∧
      (∀ u (i : G), R u i = u i) ∧
      ∀ u, ∀ x ∈ S \ F, ∀ i ∈ D.block x \ G,
        R u i = (s u - D.prescribed G x u) / D.missing G x := by
  let w : (G → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun i =>
    (LinearMap.proj (φ := fun _ : L => ℝ) i.val).comp (D.fill s)
  have hw (u) : w u ∈ A.Space S := by
    obtain ⟨v,hv,ev⟩ := D.interpolate (u := D.fill s u) fun _ hx _ hy =>
      (D.fill_sum he hp hx s u).trans (D.fill_sum he hp hy s u).symm
    exact ⟨⟨v,hv⟩,funext fun i => ev i i.property⟩
  obtain ⟨P,hP⟩ := (A.restriction S).rangeRestrict.exists_rightInverse_of_surjective
    (A.restriction S).range_rangeRestrict
  let R := A.V.subtype.comp (P.comp (w.codRestrict _ hw))
  have e (u) (i) (hi : i ∈ S) : R u i = D.fill s u i :=
    congrArg (fun v : A.Space S => v.val ⟨i,hi⟩)
      (LinearMap.congr_fun hP (w.codRestrict _ hw u))
  refine ⟨R,fun u => (P (w.codRestrict _ hw u)).property,?_,?_⟩
  · intro u i
    rw [e u _ (he.1 i.property),D.fill_kept _ _ i.property,entry_apply _ i.property]
  intro u x _ i hi
  rw [e _ _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1,D.fill_missing s u hi]

include D in
theorem face_simplex (he : A.Ex G S) (hp : G ⊂ S) : G.card = A.rankV G := by
  obtain ⟨R,hr,er,_⟩ := D.complete he hp 0
  have ht : A.Space G = ⊤ := eq_top_iff.mpr fun u _ => ⟨⟨R u,hr u⟩,funext (er u)⟩
  unfold rankV
  rw [ht,finrank_top,Module.finrank_pi,Fintype.card_coe]

#print axioms proper_iff
#print axioms complete
#print axioms face_simplex
end Winter.Cloud.StarData
