import Anderson.GeneralRate
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

open Filter Topology
open scoped ComplexInnerProductSpace
namespace Anderson.General
noncomputable section
variable {d : ℕ}

abbrev RV (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev CV (d : ℕ) := EuclideanSpace ℂ (Fin d)

def embed (x : RV d) : CV d := WithLp.toLp 2 fun i => (x i : ℂ)

theorem embed_norm (x : RV d) : ‖embed x‖ = ‖x‖ := by simp [embed,EuclideanSpace.norm_eq]

theorem embed_real_smul (t : ℝ) (x : RV d) : embed (t • x) = (t:ℂ) • embed x := by
  ext i; change ((t * x i : ℝ) : ℂ) = (t:ℂ) * (x i : ℂ); simp

theorem embed_inner (x y : RV d) : inner ℂ (embed x) (embed y) = (inner ℝ x y : ℂ) := by
  simp [embed, PiLp.inner_apply, RCLike.inner_apply]

def realOp (M : Matrix (Fin d) (Fin d) ℝ) : RV d →L[ℝ] RV d :=
  M.toEuclideanLin.toContinuousLinearMap
def complexOp (M : Matrix (Fin d) (Fin d) ℝ) : CV d →L[ℂ] CV d :=
  (M.map (fun t : ℝ => (t:ℂ))).toEuclideanLin.toContinuousLinearMap

theorem embed_apply (M : Matrix (Fin d) (Fin d) ℝ) (x : RV d) :
    embed (realOp M x) = complexOp M (embed x) := by
  ext i
  change ((∑ j, M i j * x j : ℝ) : ℂ) = ∑ j, (M i j : ℂ) * (x j : ℂ)
  simp

/-- The usual complex spectral radius of the complexified matrix acting on Euclidean space. -/
def matrixRho (M : Matrix (Fin d) (Fin d) ℝ) := spectralRadius ℂ (complexOp M)

/-- Euclidean numerical radius on the complexification. The zero vector contributes zero. -/
def matrixW (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ⨆ x : CV d, ‖inner ℂ x (complexOp M x)‖ / ‖x‖^2

theorem num_bound (M : Matrix (Fin d) (Fin d) ℝ) (x : CV d) :
    ‖inner ℂ x (complexOp M x)‖ ≤ matrixW M * ‖x‖^2 := by
  have h (z : CV d) : ‖inner ℂ z (complexOp M z)‖ ≤ ‖complexOp M‖ * ‖z‖^2 := calc
    _ ≤ ‖z‖ * ‖complexOp M z‖ := norm_inner_le_norm _ _
    _ ≤ ‖z‖ * (‖complexOp M‖ * ‖z‖) := by gcongr; exact (complexOp M).le_opNorm z
    _ = _ := by ring
  by_cases hz : x=0
  · simp [hz]
  · apply (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hz) 2)).mp
    apply le_ciSup (f := fun z : CV d => ‖inner ℂ z (complexOp M z)‖ / ‖z‖^2) _ x
    use ‖complexOp M‖
    rintro _ ⟨z,rfl⟩
    by_cases h0 : z=0
    · simp [h0]
    · exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr h0) _)).mpr (h z)

theorem power_from_spectrum (M : Matrix (Fin d) (Fin d) ℝ) {w : ℝ} (hw : 0 < w)
    (hr : matrixRho M < ENNReal.ofReal w) :
    ∃ p : ℕ, ‖((w⁻¹ : ℝ) • realOp M)^p‖ < 1 := by
  let B := ((w⁻¹:ℝ):ℂ) • complexOp M
  let A := w⁻¹ • realOp M
  have hgal : gelfandRadius (complexOp M) < w := by
    unfold matrixRho at hr
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hr
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (gelfandRadius_nonneg _)).mp hr
  have hB : gelfandRadius B < 1 := by
    dsimp [B]; rw [gelfandRadius_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw),
      ← div_eq_inv_mul]
    exact (div_lt_one hw).mpr hgal
  have hlarge := (tendsto_gelfandRadius B).eventually_lt_const hB
  obtain ⟨p, hroot, _⟩ := (hlarge.and (eventually_ge_atTop (1:ℕ))).exists
  have hpow : ‖B^p‖ < 1 := by
    by_contra! hn
    exact (not_lt.mpr (Real.one_le_rpow hn (by positivity))) hroot
  have hi (p : ℕ) (x : RV d) : embed ((A^p) x) = (B^p) (embed x) := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      change embed (w⁻¹ • realOp M ((A^p) x)) = ((w⁻¹:ℝ):ℂ) • complexOp M ((B^p) (embed x))
      rw [embed_real_smul,embed_apply,ih]
  refine ⟨p,lt_of_le_of_lt ((A^p).opNorm_le_bound (norm_nonneg (B^p)) ?_) hpow⟩
  intro x
  rw [← embed_norm ((A^p) x),hi,← embed_norm x]
  exact (B^p).le_opNorm _

#print axioms power_from_spectrum
end
end Anderson.General
