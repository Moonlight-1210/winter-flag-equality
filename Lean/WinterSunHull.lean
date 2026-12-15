import WinterSunColumns

/-! The concrete hull of twelve standard basis vectors and fourteen
doubled incidence columns. -/
noncomputable section
open scoped Classical
open AffineExtension
namespace Winter.Sun

abbrev E := Row → ℝ
def atom (i : Row) : E := fun j => if i = j then 1 else 0
def F : Finset E := Finset.univ.image atom
def S : Finset E := F ∪ Finset.univ.image col
abbrev A := polytope S

theorem atom_mem (i : Row) : atom i ∈ F := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
theorem base_sub : F ⊆ S := Finset.subset_union_left
theorem col_mem (w : Word) : col w ∈ S :=
  Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩))

theorem base_cases {x : E} (hx : x ∈ F) : ∃ i, x = atom i := by
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp hx
  exact ⟨i,e.symm⟩

theorem cases_S {x : E} (hx : x ∈ S) : (∃ i, x = atom i) ∨ ∃ w, x = col w := by
  rcases Finset.mem_union.mp hx with h|h
  · exact .inl (base_cases h)
  obtain ⟨w,_,e⟩ := Finset.mem_image.mp h
  exact .inr ⟨w,e.symm⟩

theorem binary_S {x : E} (hx : x ∈ S) (j : Row) : x j = 0 ∨ x j = 1 := by
  rcases cases_S hx with ⟨i,rfl⟩|⟨w,rfl⟩
  · unfold atom; split <;> simp
  exact col_binary w j

def coord (i : Row) : E → ℝ := fun x => x i
theorem mem_coord (i) : coord i ∈ A.V :=
  ⟨LinearMap.proj (R := ℝ) (φ := fun _ : Row => ℝ) i,0,fun _ => (add_zero _).symm⟩

theorem vertices_eq : vertices S = S := by
  ext x
  rw [mem_vertices]
  refine ⟨fun h => extremePoints_convexHull_subset h,fun hx => ?_⟩
  refine ⟨subset_convexHull ℝ _ hx,?_⟩
  rintro y hy z hz ⟨a,b,ha,hb,hab,e⟩
  ext i
  have hs : Effect S (coord i) := by
    intro t ht
    change 0 ≤ t i ∧ t i ≤ 1
    rcases binary_S ht i with h|h <;> simp [h]
  have hh := (effect_on_hull (mem_coord i)).mp hs
  have h1 : 0 ≤ y i ∧ y i ≤ 1 := hh _ hy
  have h2 : 0 ≤ z i ∧ z i ≤ 1 := hh _ hz
  have h3 : a*y i + b*z i = x i := congrFun e i
  rcases binary_S hx i with h|h
  · have he : a*y i = 0 := by linarith [mul_nonneg ha.le h1.1,mul_nonneg hb.le h2.1]
    exact ((mul_eq_zero.mp he).resolve_left ha.ne').trans h.symm
  have he : a*(1-y i) = 0 := by
    linarith [mul_nonneg ha.le (sub_nonneg.mpr h1.2),mul_nonneg hb.le (sub_nonneg.mpr h2.2)]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ha.ne')).symm.trans h.symm

def height : E → ℝ := (1/5 : ℝ) • ((∑ i : Row, coord i) - 1)
theorem height_mem : height ∈ A.V :=
  A.V.smul_mem _ (A.V.sub_mem (A.V.sum_mem (fun i _ => mem_coord i)) A.unit)

theorem mass_col (w : Word) : ∑ j : Row, col w j = 6 := by
  rw [Fintype.sum_prod_type]
  have h (i : Node) : ∑ b : Bool, col w (i,b) = 1 := by simp [col]
  simp only [h]
  norm_num [Node]

@[simp] theorem height_atom (i : Row) : height (atom i) = 0 := by
  simp [height,Finset.sum_apply,coord,atom]

@[simp] theorem height_col (w : Word) : height (col w) = 1 := by
  norm_num [height,Finset.sum_apply,coord,mass_col]

theorem col_off (w : Word) : col w ∈ S \ F := by
  refine Finset.mem_sdiff.mpr ⟨col_mem w,fun he => ?_⟩
  obtain ⟨i,hi⟩ := base_cases he
  have hh := congrArg height hi
  simp at hh

theorem top_cases {x : E} (hx : x ∈ S \ F) : ∃ w, x = col w := by
  obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp hx
  exact (cases_S h).resolve_left (by rintro ⟨i,rfl⟩; exact hn (atom_mem i))

def lin (v : Row → ℝ) := ∑ i : Row, v i • coord i
theorem lin_mem (v) : lin v ∈ A.V := A.V.sum_mem (fun i _ => A.V.smul_mem _ (mem_coord i))
@[simp] theorem lin_atom (v) (i) : lin v (atom i) = v i := by
  simp [lin,Finset.sum_apply,coord,atom,mul_ite]

theorem eval_col {u : E → ℝ} (hu : u ∈ A.V) :
    ∃ t : ℝ, ∀ w, u (col w) = t + ∑ i : Row, u (atom i) * col w i := by
  obtain ⟨l,c,e⟩ := hu
  refine ⟨-5*c,fun w => ?_⟩
  have eq : col w = ∑ i : Row, col w i • atom i := by
    ext i
    simp [Finset.sum_apply,atom,mul_ite]
  have he : l (col w) = ∑ i : Row, l (atom i) * col w i := by
    calc
      _ = l (∑ i : Row, col w i • atom i) := congrArg l eq
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
  simp only [e,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,mass_col,← he]
  ring

theorem base_face : A.MaxFace F S := by
  have ex : A.Ex F S := by
    refine ⟨base_sub,⟨_,atom_mem default⟩,height,height_mem,?_,?_⟩
    · intro x hx
      obtain ⟨_,rfl⟩ := base_cases hx
      simp
    intro x hx hn
    obtain ⟨_,rfl⟩ := top_cases (Finset.mem_sdiff.mpr ⟨hx,hn⟩)
    simp
  refine ⟨ex,⟨base_sub,Finset.sdiff_nonempty.mp ⟨_,col_off allLeaves⟩⟩,?_⟩
  rintro G ⟨hs,_,u,hu,h0,hp⟩ hf hproper x hx
  by_contra hn
  obtain ⟨w,rfl⟩ := top_cases (Finset.mem_sdiff.mpr ⟨hs hx,hn⟩)
  obtain ⟨t,e⟩ := eval_col hu
  have he (v : Word) : u (col v) = t := by
    rw [e]
    simp [fun i => h0 _ (hf (atom_mem i))]
  have ht := (he w).symm.trans (h0 _ hx)
  apply hproper.2
  intro z hz
  rcases cases_S hz with ⟨i,rfl⟩|⟨v,rfl⟩
  · exact hf (atom_mem i)
  by_contra hv
  exact (hp _ hz hv).ne' ((he v).trans ht)

theorem atom_inj : Function.Injective atom := by
  intro i j h
  have := congrFun h j
  simpa [atom] using this

def labels : Row ≃ F :=
  Equiv.ofBijective (fun i => ⟨atom i,atom_mem i⟩)
    ⟨fun _ _ h => atom_inj (congrArg Subtype.val h),by
      rintro ⟨x,hx⟩
      obtain ⟨i,rfl⟩ := base_cases hx
      exact ⟨i,rfl⟩⟩

def bary (x : E) : E → ℝ := if hx : x ∈ F then coord (labels.symm ⟨x,hx⟩) else 0
@[simp] theorem bary_atom (i : Row) : bary (atom i) = coord i := by
  rw [bary,dif_pos (atom_mem i)]
  exact congrArg coord (labels.symm_apply_apply i)

theorem barycentric : A.BinaryBarycentric S F bary := by
  intro x hx
  obtain ⟨i,rfl⟩ := base_cases hx
  rw [bary_atom]
  refine ⟨mem_coord _,fun _ hz => binary_S hz i,?_⟩
  intro y hy
  obtain ⟨j,rfl⟩ := base_cases hy
  rw [atom_inj.eq_iff]
  change (if j = i then (1:ℝ) else 0) = _
  simp only [eq_comm]
  by_cases h : i = j <;> simp [h]

#print axioms vertices_eq
#print axioms base_face
#print axioms barycentric
end Winter.Sun
