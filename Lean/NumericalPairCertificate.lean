import NumericalPairIteration

/-!
A bivariate positivity certificate for a two-row numerical index bound.
The polynomial is expanded about a rational point near its critical point.
The large coefficients below are exact Taylor coefficients.
-/
noncomputable section
namespace Winter.Numerical.Pair

def alpha : ℝ := 1116840251653243/1000000000000000
def tau : ℝ := 246683205157/1000000000000
def center : ℝ := 69578904429/1000000000000
def slope : ℝ := 505520966861/200000000000
def c0 : ℝ := 248113607988442808150192531650011086540791722808764605512401638111258097003/40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def c1 : ℝ := 72791047766354112981216418069737750591986658237385505599647763543/5000000000000000000000000000000000000000000000000000000000000000000000000000
def c2 : ℝ := 47118492135596065452866993549029151227502304741165531745585797769/50000000000000000000000000000000000000000000000000000000000000000000000000000

def Cxx (w : ℝ) : ℝ :=
      (1495053320348222400895270172656390046715729353023018374138237212453/40000000000000000000000000000000000000000000000000000000000000000) +
      (-900922778568233610987946723415322877141066834459/20000000000000000000000000000000000000000000000)*w^1 +
      (189085150107451903308122344724156397/40000000000000000000000000000000000)*w^2

def Cxy (w : ℝ) : ℝ :=
      (309894343556713761838525870634848739156732486802294063137751844639/100000000000000000000000000000000000000000000000000000000000000000) +
      (2238979915415420490193401855022759167804423790492615673/100000000000000000000000000000000000000000000000000000)*w^1 +
      (-2996413043078774188296983419771778223/100000000000000000000000000000000000)*w^2 +
      (249371852895037061302177/100000000000000000000000)*w^3

def Cyy (w : ℝ) : ℝ :=
      (767224817572813400107213448087021914060833597515335791035095563073/1000000000000000000000000000000000000000000000000000000000000000000) +
      (-71566049904017445897902143745888328246055506812878433/500000000000000000000000000000000000000000000000000000)*w^1 +
      (4548636267078324575297743397293938453521693/1000000000000000000000000000000000000000000)*w^2 +
      (-369094630619081750892633/62500000000000000000000)*w^3 +
      (246683205157/1000000000000)*w^4

def poly (a t m u : ℝ) :=
  let S := 2*(a^2+m^2-1)
  let D := 1-m^2
  let L := u*D-a*(1-m)
  S*(1-m)*u*(1+t*u)*(u+(1-m)/2) - 2*t*(1-m)*L*(u+(1-m)/2) -
    (2*L-S)*((1+t+a/2)*(1-m)-t*a^2/2)

set_option maxHeartbeats 3000000 in
theorem expansion (w v : ℝ) :
    poly alpha tau (center+w) (slope+v) =
    c0+c1*w+c2*v+Cxx w*w^2+Cxy w*w*v+Cyy w*v^2+
    (2*(alpha^2+(center+w)^2-1)*(1-(center+w))*tau)*(slope+v-1)*v^2 := by
  unfold poly alpha tau center slope Cxx Cxy Cyy c0 c1 c2
  ring

theorem cxx_pos (w : ℝ) (hu : w ≤ 381/1000) : 1 < Cxx w := by
  unfold Cxx
  linarith only [hu,sq_nonneg w]

set_option maxHeartbeats 3000000 in
theorem determinant (w : ℝ) (hu : w ≤ 381/1000) (hl : -1 ≤ w) :
    (Cxy w)^2 ≤ 4*(Cxx w-1)*(Cyy w-1/50) := by
  have hh : w^2 ≤ 1 := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_right hu (sq_nonneg w)
  have h₂ := mul_le_mul_of_nonneg_right hu (sq_nonneg (w^2))
  have h₃ := mul_le_mul_of_nonneg_right hh (sq_nonneg (w^2))
  unfold Cxy Cxx Cyy
  linarith only [h₁,h₂,h₃,sq_nonneg (w^2),sq_nonneg w,sq_nonneg (w-59/100)]

theorem remainder (w v : ℝ) :
    0 < c0+c1*w+c2*v+w^2+(1/50)*v^2 := by
  have h : 0 < c0 - (c1/2)^2 - (1/50)*(25*c2)^2 := by
    norm_num [c0,c1,c2]
  linarith only [h,sq_nonneg (w+c1/2),sq_nonneg (v+25*c2)]

theorem quadratic (w v : ℝ) (hu : w ≤ 381/1000) (hl : -1 ≤ w) :
    0 ≤ (Cxx w-1)*w^2+Cxy w*w*v+(Cyy w-1/50)*v^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*(Cxx w-1) by linarith [cxx_pos w hu])
  linarith only [sq_nonneg (2*(Cxx w-1)*w+Cxy w*v),
    mul_le_mul_of_nonneg_right (determinant w hu hl) (sq_nonneg v)]

theorem positive {m u : ℝ} (hm : |m| ≤ 9/20) (hu : 1 ≤ u) :
    0 < poly alpha tau m u := by
  let w := m-center
  let v := u-slope
  have hw : center+w = m := by unfold w; ring
  have hv : slope+v = u := by unfold v; ring
  have h := abs_le.mp hm
  have h₀ : -1 ≤ w := by unfold w center; linarith
  have h₁ : w ≤ 381/1000 := by unfold w center; linarith
  have ht : 0 ≤ 2*(alpha^2+(center+w)^2-1)*(1-(center+w))*tau := by
    rw [hw]
    have h₂ : 0 ≤ alpha^2+m^2-1 := by unfold alpha; nlinarith [sq_nonneg m]
    have h₃ : 0 ≤ 1-m := by linarith
    unfold tau
    positivity
  rw [← hw,← hv,expansion]
  linarith only [remainder w v,quadratic w v h₁ h₀,
    mul_nonneg (mul_nonneg ht (show 0 ≤ slope+v-1 by linarith)) (sq_nonneg v)]

#print axioms positive


theorem polynomial_identity {a t m n u : ℝ} (hm : |m| ≤ 9/20) (hn : n < 1)
    (hu : u*(1-n) = floorB a m n) :
    poly a t m u * (1-n) =
    (u*(1-m^2)-a*(1-m))*(1-m)*(right (floorB a m n) m n t - left a m n t) := by
  have h := abs_le.mp hm
  have h₁ : 0 < 1+m := by linarith
  have h₂ : 0 < 1-m := by linarith
  have h₃ : 0 < 1-m^2 := by nlinarith
  have h₄ : 0 < 1-n := by linarith
  have hs : 2*(a^2+m^2-1) = (u*(1-m^2)-a*(1-m))*(1-n) := by
    rw [show (u*(1-m^2)-a*(1-m))*(1-n) = u*(1-n)*(1-m^2)-a*(1-m)*(1-n) by ring,hu]
    unfold floorB
    field_simp
    ring
  rw [← hu]
  unfold poly
  dsimp only
  rw [hs]
  unfold right left
  rw [show (u*(1-n))^2/(1-n) = u^2*(1-n) by field_simp,show 1-n^2 = (1+n)*(1-n) by ring]
  field_simp
  ring

theorem certificate {m n : ℝ} (hm : |m| ≤ 9/20) (hn : n < 1)
    (hb : floorB alpha m n ≤ 9/8) :
    left alpha m n tau < right (floorB alpha m n) m n tau := by
  have h := abs_le.mp hm
  have hB := sharp_b (show 111684/100000 ≤ alpha by norm_num [alpha]) hm hn.le hb le_rfl
  have hp : 0 < 1-n := by linarith
  let u := floorB alpha m n / (1-n)
  have hu : u*(1-n) = floorB alpha m n := div_mul_cancel₀ _ hp.ne'
  have hu' : 1 ≤ u := (le_div_iff₀ hp).mpr (by linarith)
  have hh : 0 < u*(1-m^2)-alpha*(1-m) := by
    have h₁ : 0 < 1+m := by linarith
    have h₂ : 0 < 1-m^2 := by nlinarith
    apply pos_of_mul_pos_left _ hp.le
    rw [show (u*(1-m^2)-alpha*(1-m))*(1-n) = u*(1-n)*(1-m^2)-alpha*(1-m)*(1-n) by ring,hu]
    have he : floorB alpha m n*(1-m^2)-alpha*(1-m)*(1-n) = 2*(alpha^2+m^2-1) := by
      unfold floorB
      field_simp
      ring
    rw [he]
    unfold alpha
    nlinarith [sq_nonneg m]
  have he := mul_pos (positive hm hu') hp
  rw [polynomial_identity (t := tau) hm hn hu] at he
  exact sub_pos.mp (pos_of_mul_pos_right he (mul_nonneg hh.le (by linarith)))

#print axioms certificate
end Winter.Numerical.Pair
