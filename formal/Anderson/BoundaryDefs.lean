import Anderson.General

namespace Anderson.General
noncomputable section

/-- Correlations of a real unit orbit are stationary; the first memory-many
positive lags agree with the target moments. -/
def OrbitMoments {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (w : ℝ) (m : ℕ) : Prop :=
  ∃ v : H, ‖v‖ = 1 ∧
    (∀ n j : ℕ, inner ℝ ((A^n) v) ((A^(n+j)) v) = inner ℝ v ((A^j) v)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ m → inner ℝ v ((A^j) v) = w^j)

variable {d : ℕ}

/-- The complexification scaled by the actual Euclidean numerical radius. -/
def normComplex (M : Matrix (Fin d) (Fin d) ℝ) : CV d →L[ℂ] CV d :=
  (((matrixW M)⁻¹ : ℝ) : ℂ) • complexOp M

/-- A finite probability distribution on actual unit-modulus eigenvalues of
the normalized complexified operator. Zero weights are permitted. -/
def PhaseMoments (T : CV d →L[ℂ] CV d) (w : ℝ) (m : ℕ) : Prop :=
  ∃ (s : Finset ℂ) (p : ℂ → ℝ),
    (∀ z ∈ s, ‖z‖ = 1 ∧ ∃ x : CV d, x ≠ 0 ∧ T x = z • x) ∧
    (∀ z ∈ s, 0 ≤ p z) ∧ (∑ z ∈ s, p z) = 1 ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ m → ∑ z ∈ s, p z * (z^j).re = w^j

end
end Anderson.General
