import Mathlib.Tactic

/-! Exact real-coordinate certificates for the four-dimensional Anderson example.
Coordinates are reordered as (r₁,r₃,r₂,r₄), so W = (18/25) · A. -/
namespace Anderson

noncomputable section

@[ext] structure V where
  x₁ : ℝ
  x₂ : ℝ
  z₁ : ℝ
  z₂ : ℝ

def zero : V := ⟨0, 0, 0, 0⟩
def add (u v : V) : V := ⟨u.x₁+v.x₁, u.x₂+v.x₂, u.z₁+v.z₁, u.z₂+v.z₂⟩
def smul (t : ℝ) (v : V) : V := ⟨t*v.x₁, t*v.x₂, t*v.z₁, t*v.z₂⟩
def sub (u v : V) : V := add u (smul (-1) v)
def dot (u v : V) : ℝ := u.x₁*v.x₁ + u.x₂*v.x₂ + u.z₁*v.z₁ + u.z₂*v.z₂
def normSq (u : V) : ℝ := dot u u
def energy (u : V) : ℝ := u.x₁^2 + u.x₂^2 + 3*(u.z₁^2 + u.z₂^2)

abbrev w : ℝ := 18/25
abbrev eta : ℝ := 32/33

def A (u : V) : V := ⟨u.x₁/2+u.z₁, -(u.x₂/2+u.z₂), u.z₁/2, -u.z₂/2⟩
def W (u : V) : V := smul w (A u)
def L (u : V) : V := ⟨u.x₁-u.z₁, u.x₂-u.z₂, 0, 0⟩
def M (u : V) : V := ⟨u.x₁-3*u.z₁, u.x₂-3*u.z₂, 0, 0⟩
def J (u : V) : V := ⟨u.x₁, -u.x₂, u.z₁, -u.z₂⟩

theorem normSq_nonneg (u : V) : 0 ≤ normSq u := by
  unfold normSq dot
  nlinarith [sq_nonneg u.x₁, sq_nonneg u.x₂, sq_nonneg u.z₁, sq_nonneg u.z₂]

theorem energy_le (u : V) : energy u ≤ 3 * normSq u := by
  unfold energy normSq dot
  nlinarith [sq_nonneg u.x₁, sq_nonneg u.x₂]

theorem A_normSq_le (u : V) : normSq (A u) ≤ (2/3) * energy u := by
  unfold normSq dot A energy
  dsimp
  nlinarith [sq_nonneg (2*u.x₁-3*u.z₁), sq_nonneg (2*u.x₂-3*u.z₂),
    sq_nonneg u.x₁, sq_nonneg u.x₂]

theorem W_normSq_le (u : V) : normSq (W u) ≤ (7/8)^2 * normSq u := by
  unfold W smul A normSq dot
  dsimp
  have h₁ := sq_nonneg (12*u.x₁-5*u.z₁)
  have h₂ := sq_nonneg (12*u.x₂-5*u.z₂)
  nlinarith [h₁, h₂, sq_nonneg u.x₁, sq_nonneg u.x₂, sq_nonneg u.z₁, sq_nonneg u.z₂]

theorem W_rayleigh (u : V) : dot u (W u) ≤ w * normSq u := by
  unfold W smul A normSq dot
  dsimp
  nlinarith [sq_nonneg (u.x₁-u.z₁), sq_nonneg (u.x₂+u.z₂),
    sq_nonneg u.x₂, sq_nonneg u.z₂]

def loss (u v : V) : ℝ :=
  (v.x₁-u.x₁)^2 + (v.x₂+u.x₂)^2 +
    2*((v.x₁-u.z₁)^2 + (v.x₂+u.z₂)^2) +
    (v.z₁-u.z₁)^2 + (v.z₂+u.z₂)^2

theorem loss_nonneg (u v : V) : 0 ≤ loss u v := by
  unfold loss
  positivity

theorem energy_identity (u v : V) (h : dot v (A u) = normSq v) :
    energy u - energy v = loss u v := by
  unfold energy loss
  simp only [normSq, dot, A] at h
  linear_combination 4 * h

theorem L_left_bound (u v : V) : normSq (L u) ≤ (3/2) * loss u v := by
  unfold normSq dot L loss
  dsimp
  nlinarith [sq_nonneg (3*v.x₁ - u.x₁ - 2*u.z₁),
    sq_nonneg (3*v.x₂ + u.x₂ + 2*u.z₂),
    sq_nonneg (v.z₁-u.z₁), sq_nonneg (v.z₂+u.z₂)]

theorem L_right_bound (u v : V) : normSq (L v) ≤ (3/2) * loss u v := by
  unfold normSq dot L loss
  dsimp
  nlinarith [sq_nonneg (2*v.x₁ + v.z₁ - 3*u.z₁),
    sq_nonneg (2*v.x₂ + v.z₂ + 3*u.z₂),
    sq_nonneg (v.x₁-u.x₁), sq_nonneg (v.x₂+u.x₂)]

/-- Diagonal energy in coordinates measuring distance to the two different planes. -/
theorem energy_LM (v : V) : energy v ≤ (64/3)*normSq (L v) + (1024/867)*normSq (M v) := by
  unfold energy normSq dot L M
  dsimp
  nlinarith [sq_nonneg (110*(v.x₁-v.z₁)+9*(v.x₁-3*v.z₁)),
    sq_nonneg (110*(v.x₂-v.z₂)+9*(v.x₂-3*v.z₂)),
    sq_nonneg (v.x₁-3*v.z₁), sq_nonneg (v.x₂-3*v.z₂)]


/-- A linear combination of two points in the same Euclidean ball. -/
theorem mix_bound (u v : V) (a b D : ℝ)
    (hu : normSq u ≤ D) (hv : normSq v ≤ D) :
    normSq (add (smul a u) (smul b v)) ≤ (|a| + |b|)^2 * D := by
  have h₁ := normSq_nonneg (add u v)
  have h₂ := normSq_nonneg (sub u v)
  have h₃ : |dot u v| ≤ D := by
    apply abs_le.mpr
    simp only [normSq, dot, add, sub, smul] at h₁ h₂ hu hv ⊢
    constructor <;> nlinarith only [hu, hv, h₁, h₂]
  have h₄ : a*b*dot u v ≤ |a| * |b| * D := by
    calc
      _ ≤ |a*b*dot u v| := le_abs_self _
      _ = |a| * |b| * |dot u v| :=  by rw [abs_mul, abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
  have ha := mul_le_mul_of_nonneg_left hu (sq_nonneg a)
  have hb := mul_le_mul_of_nonneg_left hv (sq_nonneg b)
  have haa : |a|^2 = a^2 := sq_abs a
  have hbb : |b|^2 = b^2 := sq_abs b
  calc
    _ = a^2*normSq u + b^2*normSq v + 2*(a*b*dot u v) := by
      unfold normSq dot add smul
      dsimp
      ring
    _ ≤ a^2*D + b^2*D + 2*(|a| * |b| * D) := by linarith only [ha,hb,h₄]
    _ = _ := by
      rw [add_sq, haa, hbb]
      ring

theorem M_mix (u v : V) (t : ℝ) :
    M (add (smul (1-t) (A v)) (smul (t/w) (A u))) =
      add (smul ((1-t)/2) (J (L v))) (smul (t/w/2) (J (L u))) := by
  ext <;> simp [add, smul, M, A, J, L] <;> ring

theorem J_normSq (v : V) : normSq (J v) = normSq v := by
  unfold normSq dot J
  dsimp
  ring

theorem mix_coeff_bound (t : ℝ) (ht : |t| ≤ 25/8) :
    |(1-t)/2| + |t/w/2| ≤ 17/4 := by
  have h₁ : |1-t| ≤ 1+|t| := by
    simpa only [abs_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num), abs_neg, sub_eq_add_neg]
      using (abs_add_le (1 : ℝ) (-t))
  rw [abs_div, abs_div, abs_div]
  have htwo : |(2 : ℝ)| = 2 := by norm_num
  have hw : |w| = w := by norm_num [w]
  rw [htwo, hw]
  norm_num [w] at *
  linarith

theorem two_step (u v s : V) (t : ℝ)
    (huv : dot v (A u) = normSq v) (hvs : dot s (A v) = normSq s)
    (hs : s = add (smul (1-t) (A v)) (smul (t/w) (A u)))
    (ht : |t| ≤ 25/8) :
    energy s ≤ eta * energy u := by
  have D₁ := loss_nonneg u v
  have hl := L_right_bound v s
  have hm : normSq (M s) ≤ (867/32) * loss u v := by
    rw [hs, M_mix]
    have H := mix_bound (J (L v)) (J (L u)) ((1-t)/2) (t/w/2) ((3/2)*loss u v)
      (by rw [J_normSq]; exact L_right_bound u v)
      (by rw [J_normSq]; exact L_left_bound u v)
    have hc := mix_coeff_bound t ht
    have hp : 0 ≤ |(1-t)/2| + |t/w/2| := by positivity
    have hsq : (|(1-t)/2| + |t/w/2|)^2 ≤ (17/4 : ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ (17/4 : ℝ) + (|(1-t)/2| + |t/w/2|) by linarith)]
    have hprod := mul_le_mul_of_nonneg_right hsq (show 0 ≤ (3/2 : ℝ)*loss u v by positivity)
    linarith only [H, hprod]
  have heu := energy_identity u v huv
  have hev := energy_identity v s hvs
  have h := energy_LM s
  norm_num [eta] at *
  linarith only [h, hl, hm, heu, hev]


theorem normSq_smul (t : ℝ) (u : V) :
    normSq (smul t u) = t^2 * normSq u := by
  unfold normSq dot smul
  dsimp
  ring

theorem dot_smul_left (t : ℝ) (u v : V) :
    dot (smul t u) v = t * dot u v := by
  unfold dot smul
  dsimp
  ring

theorem dot_smul_right (t : ℝ) (u v : V) :
    dot u (smul t v) = t * dot u v := by
  unfold dot smul
  dsimp
  ring

theorem dot_sub_right (u v s : V) :
    dot u (sub v s) = dot u v - dot u s := by
  unfold dot sub add smul
  dsimp
  ring

theorem normSq_zero_iff (u : V) : normSq u = 0 ↔ u = zero := by
  constructor
  · intro h
    have h1 := sq_nonneg u.x₁
    have h2 := sq_nonneg u.x₂
    have h3 := sq_nonneg u.z₁
    have h4 := sq_nonneg u.z₂
    unfold normSq dot at h
    have e1 : u.x₁ = 0 := by nlinarith only [h,h1,h2,h3,h4]
    have e2 : u.x₂ = 0 := by nlinarith only [h,h1,h2,h3,h4]
    have e3 : u.z₁ = 0 := by nlinarith only [h,h1,h2,h3,h4]
    have e4 : u.z₂ = 0 := by nlinarith only [h,h1,h2,h3,h4]
    cases u
    simp_all [zero]
  · rintro rfl
    norm_num [normSq, dot, zero]

theorem cauchy_sq (u v : V) : (dot u v)^2 ≤ normSq u * normSq v := by
  by_cases hz : normSq v = 0
  · rw [(normSq_zero_iff v).mp hz]
    simp [dot, normSq, zero]
  · have hp : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm hz)
    have h := normSq_nonneg (sub (smul (normSq v) u) (smul (dot u v) v))
    have he :
        normSq (sub (smul (normSq v) u) (smul (dot u v) v)) =
          normSq v * (normSq u * normSq v - (dot u v)^2) := by
      unfold normSq dot sub add smul
      dsimp
      ring
    rw [he] at h
    linarith only [nonneg_of_mul_nonneg_right h hp]

def coefficient (r p : V) : ℝ := dot r (sub r p) / normSq (sub r p)

theorem projection (r p : V) :
    dot (sub r (smul (coefficient r p) (sub r p))) (sub r p) = 0 := by
  let d := sub r p
  change dot (sub r (smul (dot r d / normSq d) d)) d = 0
  by_cases h : normSq d = 0
  · have : d = zero := (normSq_zero_iff d).mp h
    rw [this]
    simp [dot, zero]
  · have H (x y v : V) : dot (sub x y) v = dot x v - dot y v := by
      unfold sub add smul dot
      dsimp
      ring
    rw [H, dot_smul_left]
    change dot r d - (dot r d / normSq d) * normSq d = 0
    rw [div_mul_cancel₀ _ h, sub_self]

theorem coefficient_bound (h p : V) (hp : dot h p = normSq h) (hz : h ≠ zero) :
    |coefficient (W h) p| ≤ 25/8 := by
  let d := sub (W h) p
  have nh : 0 < normSq h := lt_of_le_of_ne (normSq_nonneg h)
    (Ne.symm (mt (normSq_zero_iff h).mp hz))
  have hr := W_rayleigh h
  have hd : dot h d = dot h (W h) - normSq h := by
    simp only [d, dot_sub_right, hp]
  have hdle : -dot h d ≥ (1-w) * normSq h := by linarith only [hd,hr]
  have hq : 0 < (1-w) * normSq h := mul_pos (by norm_num [w]) nh
  have hd2 : ((1-w) * normSq h)^2 ≤ (dot h d)^2 := by
    have hs := mul_nonneg (sub_nonneg.mpr hdle) (show 0 ≤ -dot h d + (1-w)*normSq h by linarith)
    nlinarith only [hs]
  have HC := cauchy_sq h d
  have hk := calc
    normSq h * ((1-w)^2 * normSq h) = ((1-w)*normSq h)^2 := by ring
    _ ≤ normSq h * normSq d := le_trans hd2 HC
  have Hlow : (1-w)^2 * normSq h ≤ normSq d := le_of_mul_le_mul_left hk nh
  have nD : 0 < normSq d := lt_of_lt_of_le (mul_pos (by norm_num [w]) nh) Hlow
  have HUp := W_normSq_le h
  have HB : normSq (W h) ≤ (25/8)^2 * normSq d := by
    have q := mul_le_mul_of_nonneg_left Hlow (sq_nonneg (25/8 : ℝ))
    norm_num [w] at *
    linarith only [HUp, q]
  have HCC := cauchy_sq (W h) d
  have Hdd := mul_le_mul_of_nonneg_right HB (le_of_lt nD)
  have Habs : |dot (W h) d| ≤ (25/8)*normSq d := by
    by_contra! hgt
    have hpp : 0 < |dot (W h) d| + (25/8)*normSq d := by positivity
    have HH := mul_pos (sub_pos.mpr hgt) hpp
    have hassq : |dot (W h) d| ^ 2 = (dot (W h) d)^2 := sq_abs _
    nlinarith only [HH,hassq,HCC,Hdd]
  change |dot (W h) d / normSq d| ≤ 25/8
  rw [abs_div, abs_of_pos nD]
  exact (div_le_iff₀ nD).mpr Habs

end
end Anderson
