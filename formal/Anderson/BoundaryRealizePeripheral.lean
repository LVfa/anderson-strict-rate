import Anderson.GeneralSpectrum

namespace Anderson.General.BoundaryRealize
noncomputable section
open Complex
open scoped ComplexConjugate
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- If the Hermitian part of a linear map is positive, a kernel vector is
orthogonal to its range. Complex perturbations give the full complex identity. -/
theorem kernel_inner_range (D : E →L[ℂ] E)
    (hD : ∀ v, 0 ≤ (inner ℂ v (D v)).re) {x : E} (hx : D x = 0) (y : E) :
    inner ℂ x (D y) = 0 := by
  by_contra hn
  let b := inner ℂ x (D y)
  let c : ℂ := conj (-(((inner ℂ y (D y)).re + 1 : ℝ) : ℂ) / b)
  have hh := hD (c • x + y)
  rw [map_add, map_smul, hx, smul_zero, zero_add, inner_add_left, inner_smul_left] at hh
  have hc : conj c * b = -(((inner ℂ y (D y)).re + 1 : ℝ) : ℂ) := by
    simp [c, b, hn]
  change 0 ≤ (conj c * b + inner ℂ y (D y)).re at hh
  rw [hc] at hh
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hh
  linarith

theorem conj_mul_of_unit {z : ℂ} (hz : ‖z‖ = 1) : conj z * z = 1 := by
  simp [Complex.conj_mul', hz]

/-- A unit-modulus eigenvector of an operator of numerical radius at most one
is a left eigenvector as well, in inner-product form. -/
theorem left_eigen {T : E →L[ℂ] E} (hT : ∀ v, ‖inner ℂ v (T v)‖ ≤ ‖v‖ ^ 2)
    {z : ℂ} (hz : ‖z‖ = 1) {x : E} (hx : T x = z • x) (y : E) :
    inner ℂ x (T y) = z * inner ℂ x y := by
  let D : E →L[ℂ] E := 1 - conj z • T
  have hD (v : E) : 0 ≤ (inner ℂ v (D v)).re := by
    change 0 ≤ (inner ℂ v (v - conj z • T v)).re
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, inner_self_eq_norm_sq_to_K]
    have h := (Complex.re_le_norm (conj z * inner ℂ v (T v))).trans
      (by simpa [norm_mul, hz] using hT v)
    simpa [← Complex.ofReal_pow] using sub_nonneg.mpr h
  have hd : D x = 0 := by
    change x - conj z • T x = 0
    rw [hx, smul_smul, conj_mul_of_unit hz, one_smul, sub_self]
  have h := kernel_inner_range D hD hd y
  change inner ℂ x (y - conj z • T y) = 0 at h
  rw [inner_sub_right, inner_smul_right] at h
  calc
    _ = (z * conj z) * inner ℂ x (T y) := by rw [mul_comm z, conj_mul_of_unit hz, one_mul]
    _ = z * inner ℂ x y := by rw [mul_assoc, ← sub_eq_zero.mp h]

theorem perpendicular {T : E →L[ℂ] E} (hT : ∀ v, ‖inner ℂ v (T v)‖ ≤ ‖v‖ ^ 2)
    {z u : ℂ} (hz : ‖z‖ = 1) (hzu : z ≠ u) {x y : E}
    (hx : T x = z • x) (hy : T y = u • y) : inner ℂ x y = 0 := by
  have h := left_eigen hT hz hx y
  rw [hy, inner_smul_right] at h
  exact (mul_right_inj' (show u-z ≠ 0 from sub_ne_zero.mpr hzu.symm)).mp
    (by simp [sub_mul, h])

end
end Anderson.General.BoundaryRealize
