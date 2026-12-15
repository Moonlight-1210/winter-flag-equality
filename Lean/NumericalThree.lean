import NumericalShift
import NumericalCounterexample

/-! A second model with three constraints and a nilpotent operator. -/
noncomputable section
namespace Winter.Numerical.Shift
open SeqGraph

theorem index_interval : 9/20 ≤ index (SeqGraph q) ∧ index (SeqGraph q) ≤ 10/21 := by
  obtain ⟨y,hy,hq,he⟩ := norm_one_witness
  exact transfer_interval q shift (by norm_num) (by norm_num) cube_faces.diamond.diamond
    cube_image rot_base rot_image active ⟨y,hy,hq,0,he⟩

theorem shift_cube (x : Plane.Y) : shift (shift (shift x)) = 0 := by
  change shift (shift (shift (Plane.pt x.fst x.snd.fst x.snd.snd))) = 0
  rw [shift_pt,shift_pt,shift_pt]
  simp [Plane.pt]

theorem nilpotent_witness :
    ∃ T : SeqGraph q →L[ℝ] SeqGraph q,
      ‖T‖ = 1 ∧ radius T ≤ 10/21 ∧ ∀ x, T (T (T x)) = 0 := by
  obtain ⟨y,hy,hq,he⟩ := norm_one_witness
  refine ⟨transfer q shift,transfer_norm q shift (r := 10/21)
    (by norm_num) rot_base rot_image ⟨y,hy,hq,0,he⟩,
    transfer_radius q shift (by norm_num) rot_base active,?_⟩
  intro x
  change C q (shift (shift (shift (L q x)))) = 0
  rw [shift_cube,map_zero]

theorem three_constraints :
    Nonempty (CompleteSpace (SeqGraph q)) ∧
    Norming (R q) (Q q) ∧ CubeApprox (Q q) ∧
    (∀ T : SeqGraph q →L[ℝ] SeqGraph q, ‖(R q).comp T‖ ≤ radius T) ∧
    9/20 ≤ index (SeqGraph q) ∧ index (SeqGraph q) ≤ 10/21 := by
  obtain ⟨J,f,_,hf,hn,hh⟩ := cube_faces.diamond.diamond
  exact ⟨⟨inferInstance⟩,norming q,cube q cube_image,base q f hf hn hh,index_interval⟩

#print axioms index_interval
#print axioms nilpotent_witness
#print axioms three_constraints
end Winter.Numerical.Shift
