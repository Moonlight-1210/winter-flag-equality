import WinterAllFaces
import WinterCenterChart
import WinterOnlyProducts
import WinterPolarAudit
import WinterSyncChart

/-!
Winter's equality classification. No combinatorial model, polarity
assumption or induction hypothesis is an input to the final statements.
The affine characterization does not require a full-dimensional hull.
-/
noncomputable section
open scoped Pointwise Classical
open Set Module MeasureTheory WinterSlices
namespace Winter
universe u
section Affine
variable {E F : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The two coordinate blocks admit simultaneous centered charts.
Their synchronized body has the extension property by transport, while
its polar contains the two incompatible product configurations. -/
theorem rectangle_false [Nontrivial E] [Nontrivial F]
    {U : Set E} {V : Set F} {S : Finset (ℝ × E × F)}
    (m : Minimal (convexHull ℝ (S : Set (ℝ × E × F)))) (rect : Rectangle S U V) :
    False := by
  obtain ⟨K,T,hm,⟨hk,hc,hH,hn,hU⟩,⟨ht,hc',hH',hn',hV⟩⟩ := rectangle_blocks m rect
  obtain ⟨d,hA,hna,ha,hs⟩ := center_chart hk hc hH hn hU
  obtain ⟨e,hB,hnb,hb,hr⟩ := center_chart ht hc' hH' hn' hV
  let f := flipHeight.prodCongr (d.prodCongr e)
  have hi : Minimal (f '' sync K T) :=
    hm.image f.toAffineMap f.symm.toAffineMap (fun _ _ => f.symm_apply_apply _)
  unfold f at hi
  rw [sync_image] at hi
  have he : 1 < finrank ℝ (ℝ × E) := by
    rw [finrank_prod,finrank_self]
    exact Nat.lt_add_of_pos_right finrank_pos
  have hf : 1 < finrank ℝ (ℝ × F) := by
    rw [finrank_prod,finrank_self]
    exact Nat.lt_add_of_pos_right finrank_pos
  exact PolarFactor.sync_not_extends hA hna he ha hs hB hnb hf hb hr hi.hull hi.sharp

/-- Classification by bounded extension of affine functions on faces. -/
theorem extension_iff_hannerFace {K : Set E} (hk : FiniteHull K) (hn : K.Nonempty) :
    ExtendsEffects K ↔ HannerFace K := by
  refine ⟨fun he => ?_,HannerFace.extendsEffects⟩
  by_contra hb
  obtain ⟨D,_,_,_,T,_,m,⟨F,h⟩,hp⟩ := only_products hk hn he hb
  obtain ⟨U,V,_,_,S,P,Q,hm,hr⟩ := minimal_rectangle m h (hp F h).2
  exact rectangle_false hm hr

end Affine
section Euclidean
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E}

/-- Winter, Conjecture 3(ii), using the maximal chains of all nonempty
convex extreme subsets, including the polytope itself. -/
theorem conjecture_3_ii (hk : FiniteHull K) (hs : affineSpan ℝ K = ⊤) :
    W K = allFlagCount K ↔ HannerFace K := by
  have hn : K.Nonempty := (affineSpan_nonempty ℝ).mp ⟨0,by rw [hs]; trivial⟩
  rw [← extension_iff_hannerFace hk hn]
  obtain ⟨S,rfl⟩ := hk
  rw [affineSpan_convexHull] at hs
  exact all_flag_equality_iff hs

theorem equality_iff_hannerFace (hk : FiniteHull K) (hs : affineSpan ℝ K = ⊤) :
    W K = flagCount K ↔ HannerFace K := by
  rw [← conjecture_3_ii hk hs]
  obtain ⟨S,rfl⟩ := hk
  rw [allFlagCount_eq]

/-- The origin-symmetric specialization of the equality theorem. -/
theorem symmetric_makai_iff (hk : FiniteHull K) (hs : affineSpan ℝ K = ⊤)
    (hc : ∀ x ∈ K, -x ∈ K) :
    W K = allFlagCount K ↔ Hanner K := by
  rw [conjecture_3_ii hk hs]
  exact ⟨fun h => h.centered hc,HannerFace.of_hanner⟩

/-- The equality in Winter's formula (2) with the polar of K itself. -/
theorem conjecture_3_i (hk : FiniteHull K) (hs : affineSpan ℝ K = ⊤)
    (hc : -K = K) :
    volume.real K * volume.real (Makai.polar K) =
      (2:ℝ) ^ finrank ℝ E / (↑((finrank ℝ E).factorial) : ℝ)^2 * allFlagCount K ↔
      Hanner K := by
  have hconv : Convex ℝ K := by
    obtain ⟨S,rfl⟩ := hk
    exact convex_convexHull ℝ _
  have hneg : ∀ x ∈ K, -x ∈ K := fun _ hx => hc.subset (Set.neg_mem_neg.mpr hx)
  rw [← symmetric_makai_iff hk hs hneg,W,Makai.polar_difference hconv hc,
    measureReal_def volume ((2:ℝ)⁻¹ • Makai.polar K),
    Measure.addHaar_smul_of_nonneg volume (by norm_num : (0:ℝ) ≤ 2⁻¹), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rw [← measureReal_def,inv_pow]
  field_simp


theorem strict_iff_not_hannerFace (hk : FiniteHull K) (hs : affineSpan ℝ K = ⊤) :
    W K < allFlagCount K ↔ ¬ HannerFace K := by
  rw [← conjecture_3_ii hk hs]
  obtain ⟨S,rfl⟩ := hk
  rw [affineSpan_convexHull] at hs
  exact (all_flag_inequality hs).lt_iff_ne

end Euclidean
#print axioms rectangle_false
#print axioms extension_iff_hannerFace
#print axioms conjecture_3_ii
#print axioms equality_iff_hannerFace
#print axioms symmetric_makai_iff
#print axioms conjecture_3_i
#print axioms strict_iff_not_hannerFace
end Winter
