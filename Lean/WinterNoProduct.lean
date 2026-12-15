import WinterMinimal
import WinterRetract
import WinterSplit

/-!
Exclusion of a product at either projection of a minimal synchronized
body. Ambient product coordinates are constructed from independence and
full intrinsic dimension. Both factors of the resulting product of the
whole body are affine retracts of smaller dimension.
-/
noncomputable section
open Set Module WinterSlices
open scoped Pointwise Classical
namespace Winter
universe u
variable {E F D : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {P : Set E} {Q : Set F}

private theorem pos_adim [FiniteDimensional ℝ E] (hp : P.Nontrivial) : 0 < adim P := by
  obtain ⟨x,hx,y,hy,hn⟩ := hp
  exact Module.finrank_pos_iff.mpr ⟨⟨x-y,vsub_mem_vectorSpan ℝ hx hy⟩,0,fun he =>
    hn (sub_eq_zero.mp (congrArg Subtype.val he))⟩

theorem Minimal.no_product [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (m : Minimal (P ×ˢ Q)) (hp : P.Nontrivial) (hq : Q.Nontrivial) : False := by
  obtain ⟨x,hx⟩ := hp.nonempty
  obtain ⟨y,hy⟩ := hq.nonempty
  have hP : FiniteHull P := by
    have h := m.hull.image (AffineMap.fst : E × F →ᵃ[ℝ] E)
    change FiniteHull (Prod.fst '' (P ×ˢ Q)) at h
    rwa [fst_image_prod _ hq.nonempty] at h
  have hQ : FiniteHull Q := by
    have h := m.hull.image (AffineMap.snd : E × F →ᵃ[ℝ] F)
    change FiniteHull (Prod.snd '' (P ×ˢ Q)) at h
    rwa [snd_image_prod hp.nonempty] at h
  have ep : ExtendsEffects P :=
    m.sharp.retract AffineMap.fst ((AffineMap.id ℝ E).prod (AffineMap.const ℝ E y))
      continuous_fst (fun _ hz => hz.1) (fun _ hz => ⟨hz,hy⟩) (fun _ _ => rfl)
  have eq : ExtendsEffects Q :=
    m.sharp.retract AffineMap.snd ((AffineMap.const ℝ F x).prod (AffineMap.id ℝ F))
      continuous_snd (fun _ hz => hz.2) (fun _ hz => ⟨hx,hz⟩) (fun _ _ => rfl)
  have dl : adim P < adim (P ×ˢ Q) := by
    rw [adim_prod hp.nonempty hq.nonempty]
    exact Nat.lt_add_of_pos_right (pos_adim hq)
  have dr : adim Q < adim (P ×ˢ Q) := by
    rw [adim_prod hp.nonempty hq.nonempty]
    exact Nat.lt_add_of_pos_left (pos_adim hp)
  exact m.bad ((m.smaller hP hp.nonempty ep dl).prod (m.smaller hQ hq.nonempty eq dr))

theorem Minimal.no_product_image [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ D] {K : Set D} (m : Minimal K)
    (e : D ≃ᵃ[ℝ] E × F) (he : e '' K = P ×ˢ Q)
    (hp : P.Nontrivial) (hq : Q.Nontrivial) : False := by
  have hm : Minimal (e '' K) :=
    m.image e.toAffineMap e.symm.toAffineMap (fun x _ => e.symm_apply_apply x)
  rw [he] at hm
  exact hm.no_product hp hq

private theorem coord_nontrivial (hp : P.Nontrivial) {x : E} (hx : x ∈ P) :
    {z : vectorSpan ℝ P | (z:E)+x ∈ P}.Nontrivial := by
  obtain ⟨a,ha,b,hb,hn⟩ := hp
  refine ⟨⟨a-x,vsub_mem_vectorSpan ℝ ha hx⟩,?_,⟨b-x,vsub_mem_vectorSpan ℝ hb hx⟩,?_,?_⟩
  · change a-x+x ∈ P
    simpa
  · change b-x+x ∈ P
    simpa
  intro he
  exact hn (sub_left_inj.mp (congrArg Subtype.val he))

/-- ProductShape makes no ambient-coordinate assertion. Full dimension
upgrades the direct sum of direction spaces to an affine equivalence. -/
theorem ProductShape.coordinates {K : Set E}
    (h : ProductShape K) (hs : vectorSpan ℝ K = ⊤) :
    ∃ (A B : Submodule ℝ E) (X : Set A) (Y : Set B),
      X.Nontrivial ∧ Y.Nontrivial ∧ ∃ e : E ≃ᵃ[ℝ] A × B, e '' K = X ×ˢ Y := by
  obtain ⟨P,Q,hp,hq,_,_,hd,rfl⟩ := h
  obtain ⟨x,hx⟩ := hp.nonempty
  obtain ⟨y,hy⟩ := hq.nonempty
  let A := vectorSpan ℝ P
  let B := vectorSpan ℝ Q
  let s := A.subtype.coprod B.subtype
  have hi : Function.Injective s := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨p,q⟩ he
    change (p:E)+(q:E) = 0 at he
    have hz := eq_neg_of_add_eq_zero_left he
    have hp0 : (p:E) = 0 := Submodule.disjoint_def.mp hd p p.property
      (hz.symm ▸ B.neg_mem q.property)
    have hq0 : (q:E) = 0 := by simpa [hp0] using he
    exact Prod.ext (Subtype.ext hp0) (Subtype.ext hq0)
  have ho : Function.Surjective s := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hs,vectorSpan_def,Submodule.span_le]
    rintro _ ⟨a,ha,b,hb,rfl⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp ha
    obtain ⟨p,hp',q,hq',rfl⟩ := mem_add.mp hb
    refine ⟨(⟨u-p,vsub_mem_vectorSpan ℝ hu hp'⟩,⟨v-q,vsub_mem_vectorSpan ℝ hv hq'⟩),?_⟩
    change u-p+(v-q) = u+v-(p+q)
    abel
  let l : (A × B) ≃ₗ[ℝ] E := LinearEquiv.ofBijective s ⟨hi,ho⟩
  let d := l.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E (x+y))
  have hd' (a : A) (b : B) : d (a,b) = ((a:E)+x)+((b:E)+y) := by
    change x+y+((a:E)+(b:E)) = _
    abel
  refine ⟨A,B,_,_,coord_nontrivial hp hx,coord_nontrivial hq hy,d.symm,?_⟩
  ext ⟨a,b⟩
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨p,hp',q,hq',rfl⟩ := mem_add.mp hz
    let u : A := ⟨p-x,vsub_mem_vectorSpan ℝ hp' hx⟩
    let v : B := ⟨q-y,vsub_mem_vectorSpan ℝ hq' hy⟩
    have huv : d (u,v) = p+q := by rw [hd']; simp [u,v]
    rw [← he,← huv,d.symm_apply_apply]
    change (p-x+x ∈ P ∧ q-y+y ∈ Q)
    simpa using And.intro hp' hq'
  rintro ⟨ha,hb⟩
  refine ⟨d (a,b),?_,d.symm_apply_apply _⟩
  rw [hd']
  exact mem_add.mpr ⟨_,ha,_,hb,rfl⟩

#print axioms Minimal.no_product
#print axioms ProductShape.coordinates
end Winter

namespace WinterSlices
open Winter
universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Set (ℝ × E)} {T : Set (ℝ × F)}

/-- The finite-presentation assumption on K is unnecessary for this
contradiction. Minimality already supplies the presentation of the product. -/
theorem no_sync_product (m : Minimal (sync K T)) (hk : Layered K) (ht : Layered T)
    (_hK : FiniteHull K) (hU : vectorSpan ℝ (cut K 0) = ⊤)
    (hp : ProductShape K) : False := by
  have hfull := full_rank_of_bottom hk.both hk.both.1 hU (Subset.refl _)
  have hd : adim (basePlane K) + 1 = adim K := by
    have he : basePlane K = ({0} : Set ℝ) ×ˢ cut K 0 := by
      ext ⟨t,x⟩
      change ((t,x) ∈ K ∧ t = 0) ↔ (t = 0 ∧ (0,x) ∈ K)
      constructor
      · rintro ⟨h,rfl⟩
        exact ⟨rfl,h⟩
      rintro ⟨rfl,h⟩
      exact ⟨h,rfl⟩
    rw [he,adim_prod (singleton_nonempty 0) hk.both.1,hfull]
    unfold adim
    rw [vectorSpan_singleton,hU]
    simp
  have hs : vectorSpan ℝ K = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_prod,Module.finrank_self,add_comm]
    exact hfull
  obtain ⟨A,B,X,Y,hx,hy,e,he⟩ := hp.coordinates hs
  have hn (p) (h : p ∈ K) : 0 ≤ p.1 := (hk.decompose h).1.1
  rcases split_sync e he hx hy hn hd hk.both ht.both with
    ⟨_,hn₁,hn₂,f,hf⟩ | ⟨_,hn₁,hn₂,f,hf⟩
  · exact m.no_product_image f hf hn₁ hn₂
  exact m.no_product_image f hf hn₁ hn₂

#print axioms no_sync_product
end WinterSlices
