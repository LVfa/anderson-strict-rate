import Anderson.BoundaryTheorem
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Filter Topology
namespace Anderson.General
noncomputable section

theorem boundary_unit_cos {z : ℂ} (hz : ‖z‖=1) (j : ℕ) :
    (z^j).re = Real.cos ((j:ℝ)*z.arg) := by
  have h : Complex.exp ((z.arg:ℂ)*Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  calc
    _ = ((Complex.exp ((z.arg:ℂ)*Complex.I))^j).re :=
      congrArg (fun t : ℂ => (t^j).re) h.symm
    _ = _ := by rw [← Complex.exp_nat_mul]; simp [Complex.exp_re,Complex.mul_re,Complex.mul_im]

/-- A phase law stated with the original matrix entries and actual real cosines. -/
def AngularPhaseMoments {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) : Prop :=
  ∃ (s : Finset ℂ) (p : ℂ → ℝ),
    (∀ z ∈ s, ‖z‖ = 1 ∧ ∃ x : CV d, x ≠ 0 ∧
      ∀ i, (∑ j, (M i j : ℂ) * x j) = ((matrixW M:ℂ)*z) * x i) ∧
    (∀ z ∈ s, 0 ≤ p z) ∧ (∑ z ∈ s, p z) = 1 ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ m → ∑ z ∈ s, p z * Real.cos ((j:ℝ)*z.arg) = matrixW M ^ j

theorem phaseMoments_iff_angular {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hw : 0 < matrixW M) (m : ℕ) :
    PhaseMoments (normComplex M) (matrixW M) m ↔ AngularPhaseMoments M m := by
  have heq (z : ℂ) (x : CV d) : normComplex M x = z • x ↔
      ∀ i, (∑ j, (M i j : ℂ) * x j) = ((matrixW M:ℂ)*z)*x i := by
    rw [normComplex_eigen_iff M hw]
    constructor
    · intro h i
      exact congrArg (fun y : CV d => y i) h
    · intro h
      ext i : 1
      exact h i
  constructor
  · rintro ⟨s,p,hp,hn,ht,hm⟩
    refine ⟨s,p,?_,hn,ht,?_⟩
    · intro z hz
      obtain ⟨hu,x,hx,he⟩ := hp z hz
      exact ⟨hu,x,hx,(heq z x).mp he⟩
    · intro j hj hjm
      rw [← hm j hj hjm]
      apply Finset.sum_congr rfl
      intro z hz
      rw [boundary_unit_cos (hp z hz).1]
  · rintro ⟨s,p,hp,hn,ht,hm⟩
    refine ⟨s,p,?_,hn,ht,?_⟩
    · intro z hz
      obtain ⟨hu,x,hx,he⟩ := hp z hz
      exact ⟨hu,x,hx,(heq z x).mpr he⟩
    · intro j hj hjm
      rw [← hm j hj hjm]
      apply Finset.sum_congr rfl
      intro z hz
      rw [boundary_unit_cos (hp z hz).1]

/-- Literal supremum of the normalized residual root limsup compared with the
probability law on the phases of eigenvalues of the original matrix. -/
theorem matrix_boundary_literal (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hw : 0 < matrixW M) (hw1 : matrixW M < 1) (m : ℕ) (hm : 1 ≤ m) :
    sSup {q : ℝ | ∃ x : RV d, x ≠ 0 ∧ q = limsup (fun n : ℕ =>
      (‖residual (realOp M) m x n‖ / ‖x‖)^((n:ℝ)⁻¹)) atTop} < matrixW M ↔
      ¬ AngularPhaseMoments M m :=
  (matrix_boundary_sup_iff M hw hw1 m hm).trans (not_congr (phaseMoments_iff_angular M hw m))

#print axioms matrix_boundary_literal
end
end Anderson.General
