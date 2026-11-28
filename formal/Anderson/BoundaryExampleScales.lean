import Anderson.BoundaryExample

/-! Spectral radius and operator norms of the separating example. -/
namespace Anderson.General
noncomputable section

/-- Spectrum of the entrywise complexification, including the interior eigenvalue. -/
theorem boundaryExample_spectrum :
    spectrum ℂ (boundaryExampleMatrix.map (fun r : ℝ => (r : ℂ))) =
      ({1/2,-1/4} : Set ℂ) := by
  let M := boundaryExampleMatrix.map (fun r : ℝ => (r : ℂ))
  have ht : M.IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [M,boundaryExampleMatrix] at *
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  change Polynomial.IsRoot M.charpoly z ↔ _
  rw [Matrix.charpoly_of_isUpperTriangular M ht]
  simp [Polynomial.IsRoot,Fin.prod_univ_succ,M,boundaryExampleMatrix,sub_eq_zero]

/-- The complex spectral radius and numerical radius coincide. -/
theorem boundaryExample_rho :
    matrixRho boundaryExampleMatrix = ENNReal.ofReal (matrixW boundaryExampleMatrix) := by
  rw [matrixRho_eq,spectralRadius_eq_of_unital,boundaryExample_spectrum,boundaryExample_matrixW]
  simp only [iSup_insert, iSup_singleton]
  change ‖(1/2 : ℂ)‖ₑ ⊔ ‖(-1/4 : ℂ)‖ₑ = ENNReal.ofReal (1/2)
  rw [← ofReal_norm,← ofReal_norm]
  norm_num [sup_eq_left]

/-- On the real third coordinate vector the squared output norm is 5/16.
Consequently the real and complex Euclidean operator norms both exceed w. -/
theorem boundaryExample_w_lt_opNorm :
    matrixW boundaryExampleMatrix < ‖realOp boundaryExampleMatrix‖ ∧
    matrixW boundaryExampleMatrix < ‖complexOp boundaryExampleMatrix‖ := by
  let e : RV 3 := WithLp.toLp 2 ![(0:ℝ),0,1]
  have h₁ : ‖e‖ = 1 := by norm_num [EuclideanSpace.norm_eq,Fin.sum_univ_succ,e]
  have hcoords : realOp boundaryExampleMatrix e = WithLp.toLp 2 ![(0:ℝ),-1/2,-1/4] := by
    ext i : 1
    change (∑ j, boundaryExampleMatrix i j * e j) = ![(0:ℝ),-1/2,-1/4] i
    fin_cases i <;> norm_num [boundaryExampleMatrix, Fin.sum_univ_succ,e]
  have hsq : ‖realOp boundaryExampleMatrix e‖^2 = 5 / 16 := by
    rw [hcoords]
    norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  have hw : matrixW boundaryExampleMatrix < ‖realOp boundaryExampleMatrix e‖ := by
    rw [boundaryExample_matrixW]
    nlinarith [norm_nonneg (realOp boundaryExampleMatrix e)]
  constructor
  · exact hw.trans_le (by simpa [h₁] using (realOp boundaryExampleMatrix).le_opNorm e)
  · rw [← embed_norm (realOp boundaryExampleMatrix e),embed_apply] at hw
    exact hw.trans_le (by simpa [embed_norm,h₁] using (complexOp boundaryExampleMatrix).le_opNorm (embed e))

#print axioms boundaryExample_spectrum
#print axioms boundaryExample_rho
#print axioms boundaryExample_w_lt_opNorm

end
end Anderson.General

