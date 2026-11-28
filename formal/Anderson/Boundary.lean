import Anderson.BoundaryTheorem
import Anderson.BoundaryFixedBlock
import Anderson.BoundaryExampleScales
import Anderson.BoundaryLiteral

namespace Anderson.General
noncomputable section

/-- The contact test is inconclusive for the three-dimensional example, yet
ordinary AA(1) has worst root factor strictly less than one half. -/
theorem boundaryExample_worst_strict : matrixWorst boundaryExampleMatrix 1 < 1/2 := by
  have hw : 0 < matrixW boundaryExampleMatrix := by rw [boundaryExample_matrixW]; norm_num
  have hw1 : matrixW boundaryExampleMatrix < 1 := by rw [boundaryExample_matrixW]; norm_num
  simpa only [boundaryExample_matrixW] using
    (matrix_boundary_sup_iff boundaryExampleMatrix hw hw1 1 le_rfl).mpr
      boundaryExample_no_phase_moments

/-- Seven is a length for the normalized energy inequality in this example. -/
theorem boundaryExample_energy_seven :
    ∃ C : Ando ((matrixW boundaryExampleMatrix)⁻¹ • realOp boundaryExampleMatrix),
      ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ u : ℕ → RV 3,
        WindowRules ((matrixW boundaryExampleMatrix)⁻¹ • realOp boundaryExampleMatrix)
          (matrixW boundaryExampleMatrix) 1 u → ∀ k, C.energy (u (k+7)) ≤ η*C.energy (u k) := by
  have hw : 0 < matrixW boundaryExampleMatrix := by rw [boundaryExample_matrixW]; norm_num
  have hw1 : matrixW boundaryExampleMatrix < 1 := by rw [boundaryExample_matrixW]; norm_num
  exact matrix_boundary_energy_block boundaryExampleMatrix hw hw1 1 boundaryExample_no_phase_moments

#print axioms boundaryExample_worst_strict
#print axioms boundaryExample_energy_seven

end
end Anderson.General
