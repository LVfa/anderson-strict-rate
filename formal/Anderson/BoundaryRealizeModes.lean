import Anderson.BoundaryDefs
import Anderson.BoundaryRealizePeripheral

namespace Anderson.General.BoundaryRealize
noncomputable section
open Complex Finset
open scoped ComplexConjugate
variable {d : ℕ}

def reVec (x : CV d) : RV d := WithLp.toLp 2 fun i => (x i).re

def barVec (x : CV d) : CV d := WithLp.toLp 2 fun i => conj (x i)

theorem barVec_smul (c : ℂ) (x : CV d) : barVec (c • x) = conj c • barVec x := by
  ext i
  change conj (c * x i) = conj c * conj (x i)
  exact map_mul _ _ _

theorem reVec_real_smul (c : ℝ) (x : CV d) : reVec ((c : ℂ) • x) = c • reVec x := by
  ext i
  change ((c:ℂ) * x i).re = c * (x i).re
  simp

theorem barVec_op (M : Matrix (Fin d) (Fin d) ℝ) (x : CV d) :
    barVec (normComplex M x) = normComplex M (barVec x) := by
  ext i
  change conj (((matrixW M)⁻¹ : ℝ) * (∑ j, (M i j : ℂ) * x j)) =
    ((matrixW M)⁻¹ : ℝ) * (∑ j, (M i j : ℂ) * conj (x j))
  simp

theorem reVec_op (M : Matrix (Fin d) (Fin d) ℝ) (x : CV d) :
    reVec (normComplex M x) = ((matrixW M)⁻¹ • realOp M) (reVec x) := by
  ext i
  change ((((matrixW M)⁻¹ : ℝ) : ℂ) * (∑ j, (M i j : ℂ) * x j)).re =
    (matrixW M)⁻¹ * (∑ j, M i j * (x j).re)
  simp [Complex.re_sum]

theorem reVec_orbit (M : Matrix (Fin d) (Fin d) ℝ) {z : ℂ} {x : CV d}
    (hx : normComplex M x = z • x) (n : ℕ) :
    (((matrixW M)⁻¹ • realOp M)^n) (reVec x) = reVec (z^n • x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, ← reVec_op, map_smul, hx, smul_smul, pow_succ]

/-- The real part of a complex eigenvector may vanish. Multiplying by i in
that case and then normalizing produces a real part of norm one. -/
theorem normalized_phase_vector {T : CV d →L[ℂ] CV d} {z : ℂ}
    (h : ∃ x : CV d, x ≠ 0 ∧ T x = z • x) :
    ∃ x : CV d, ‖reVec x‖ = 1 ∧ T x = z • x := by
  obtain ⟨q, hq, hT⟩ := h
  have scale (c : ℂ) : T (c • q) = z • (c • q) := by rw [map_smul, hT, smul_comm]
  have hh : ∃ u : CV d, reVec u ≠ 0 ∧ T u = z • u := by
    by_cases hr : reVec q = 0
    · refine ⟨I • q, ?_, scale I⟩
      intro hi
      apply hq
      ext i
      have hr' := congrArg (fun v : RV d => v i) hr
      have hi' := congrArg (fun v : RV d => v i) hi
      change (q i).re = 0 at hr'
      change (I * q i).re = 0 at hi'
      apply Complex.ext
      · exact hr'
      · simpa [Complex.mul_re] using hi'
    · exact ⟨q, hr, hT⟩
  obtain ⟨u, hu, he⟩ := hh
  refine ⟨((‖reVec u‖⁻¹ : ℝ) : ℂ) • u, ?_, ?_⟩
  · rw [reVec_real_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr hu
  · rw [map_smul, he, smul_comm]

theorem twice_inner_real (x y : CV d) :
    2 * inner ℝ (reVec x) (reVec y) =
      (inner ℂ x y).re + (inner ℂ (barVec x) y).re := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.re_sum, reVec, barVec,
    RCLike.conj_to_real, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re]
  ring

theorem twice_mode_inner (r s : ℂ) (x y : CV d) :
    2 * inner ℝ (reVec (r • x)) (reVec (s • y)) =
      (conj r * s * inner ℂ x y).re + (r * s * inner ℂ (barVec x) y).re := by
  rw [twice_inner_real, barVec_smul]
  simp only [inner_smul_left, inner_smul_right, RingHomCompTriple.comp_apply]
  simp [mul_assoc]
  ring

theorem normalized_num (M : Matrix (Fin d) (Fin d) ℝ) (hw : 0 < matrixW M)
    (v : CV d) : ‖inner ℂ v (normComplex M v)‖ ≤ ‖v‖^2 := by
  change ‖inner ℂ v ((((matrixW M)⁻¹ : ℝ) : ℂ) • complexOp M v)‖ ≤ ‖v‖^2
  rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw),
    ← div_eq_inv_mul]
  exact (div_le_iff₀ hw).mpr (by simpa [mul_comm] using num_bound M v)

theorem barVec_eigen (M : Matrix (Fin d) (Fin d) ℝ) {z : ℂ} {x : CV d}
    (hx : normComplex M x = z • x) : normComplex M (barVec x) = conj z • barVec x := by
  rw [← barVec_op, hx, barVec_smul]

theorem unit_shift {z : ℂ} (hz : ‖z‖ = 1) (n j : ℕ) :
    conj (z^n) * z^(n+j) = z^j := by
  rw [map_pow, pow_add, ← mul_assoc, ← mul_pow, conj_mul_of_unit hz, one_pow, one_mul]

theorem same_phase (M : Matrix (Fin d) (Fin d) ℝ) (hw : 0 < matrixW M)
    {z : ℂ} (hz : ‖z‖ = 1) {x : CV d} (hx : normComplex M x = z • x)
    (hu : ‖reVec x‖ = 1) (n j : ℕ) :
    inner ℝ ((((matrixW M)⁻¹ • realOp M)^n) (reVec x))
      ((((matrixW M)⁻¹ • realOp M)^(n+j)) (reVec x)) = (z^j).re := by
  rw [reVec_orbit M hx, reVec_orbit M hx]
  have h := twice_mode_inner (z^n) (z^(n+j)) x x
  have h₀ := twice_inner_real x x
  rw [real_inner_self_eq_norm_sq, hu] at h₀
  rw [unit_shift hz] at h
  have hd : (z^j * inner ℂ x x).re = (z^j).re * (inner ℂ x x).re := by
    simp [Complex.mul_re, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  rw [hd] at h
  by_cases hc : conj z = z
  · have hc' (k : ℕ) : conj (z^k) = z^k := by simp [hc]
    have h1 : z^n * z^(n+j) = z^j := by rw [← hc' n]; exact unit_shift hz n j
    have h2 : (z^j).im = 0 := by
      have := congrArg Complex.im (hc' j)
      change (conj (z^j)).im = (z^j).im at this
      rw [Complex.conj_im] at this
      linarith
    rw [h1, Complex.mul_re (z^j) (inner ℂ (barVec x) x), h2, zero_mul, sub_zero] at h
    nlinarith only [h, h₀, congrArg ((z^j).re * ·) h₀]
  · have ho := perpendicular (normalized_num M hw) (show ‖conj z‖ = 1 by simpa)
      hc (barVec_eigen M hx) hx
    rw [ho, mul_zero, Complex.zero_re, add_zero] at h
    rw [ho, Complex.zero_re, add_zero] at h₀
    nlinarith only [h, h₀, congrArg ((z^j).re * ·) h₀]

theorem diff_phases (M : Matrix (Fin d) (Fin d) ℝ) (hw : 0 < matrixW M)
    {z u : ℂ} (hz : ‖z‖ = 1) (hd : z.re ≠ u.re) {x y : CV d}
    (hx : normComplex M x = z • x) (hy : normComplex M y = u • y) (n k : ℕ) :
    inner ℝ ((((matrixW M)⁻¹ • realOp M)^n) (reVec x))
      ((((matrixW M)⁻¹ • realOp M)^k) (reVec y)) = 0 := by
  rw [reVec_orbit M hx, reVec_orbit M hy]
  have h := twice_mode_inner (z^n) (u^k) x y
  have h1 := perpendicular (normalized_num M hw) hz (fun hzu => hd (congrArg Complex.re hzu)) hx hy
  have h2 := perpendicular (normalized_num M hw) (show ‖conj z‖ = 1 by simpa)
      (fun hzcu => hd (by simpa using congrArg Complex.re hzcu)) (barVec_eigen M hx) hy
  rw [h1, h2, mul_zero, mul_zero] at h
  simpa only [Complex.zero_re, zero_add, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using h

end
end Anderson.General.BoundaryRealize
