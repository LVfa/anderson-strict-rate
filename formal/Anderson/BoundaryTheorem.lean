import Anderson.BoundarySpectralExtract
import Anderson.BoundarySpectralRealize
import Anderson.BoundaryAttain
import Anderson.BoundaryRate
import Anderson.BoundaryCeiling

namespace Anderson.General
noncomputable section
variable {d : ℕ}

theorem phaseMoments_iff_orbitMoments (M : Matrix (Fin d) (Fin d) ℝ)
    (hw : 0 < matrixW M) (m : ℕ) :
    PhaseMoments (normComplex M) (matrixW M) m ↔
      OrbitMoments ((matrixW M)⁻¹ • realOp M) (matrixW M) m :=
  ⟨orbitMoments_of_phaseMoments M hw, phaseMoments_of_orbitMoments M⟩

/-- A single real initialization attains the ceiling at every index. The
vector equality uses the powers of the original, unnormalized operator. -/
theorem matrix_boundary_attains (M : Matrix (Fin d) (Fin d) ℝ) (hw : 0 < matrixW M)
    (m : ℕ) (hp : PhaseMoments (normComplex M) (matrixW M) m) :
    ∃ v : RV d, ‖v‖ = 1 ∧
      (∀ k : ℕ, residual (realOp M) m v k = (realOp M ^ k) v) ∧
      (∀ k : ℕ, ‖residual (realOp M) m v k‖ = matrixW M ^ k) ∧
      rootFactor (residual (realOp M) m v) v = matrixW M := by
  let w := matrixW M
  let A := w⁻¹ • realOp M
  have hW : w • A = realOp M := by simp [A,smul_smul,show w ≠ 0 from hw.ne']
  have horb := (phaseMoments_iff_orbitMoments M hw m).mp hp
  obtain ⟨v,hv,hr,hn,hf⟩ := orbitMoments_attain hw horb
  change (∀ k : ℕ, residual (w • A) m v k = w^k • (A^k) v) at hr
  change (∀ k : ℕ, ‖residual (w • A) m v k‖ = w^k) at hn
  change rootFactor (residual (w • A) m v) v = w at hf
  rw [hW] at hr hn hf
  refine ⟨v,hv,?_,hn,hf⟩
  intro k
  rw [hr]
  have applyW (x : RV d) : w • A x = realOp M x :=
    congrArg (fun T : RV d →L[ℝ] RV d => T x) hW
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = w • A (w^k • (A^k) v) := by
        simp only [pow_succ' w,pow_succ' A,mul_apply_eq_comp,map_smul,smul_smul]
      _ = realOp M (w^k • (A^k) v) := applyW _
      _ = _ := by rw [ih,pow_succ' (realOp M),mul_apply_eq_comp]

/-- When the actual peripheral phases fail the finite LP, all initial
residuals and shifts share geometric and Euclidean raw-block estimates. -/
theorem matrix_boundary_uniform (M : Matrix (Fin d) (Fin d) ℝ) (hw : 0 < matrixW M)
    (hw1 : matrixW M < 1) (m : ℕ)
    (hno : ¬ PhaseMoments (normComplex M) (matrixW M) m) :
    (∃ g : ℝ, 0 < g ∧ g < matrixW M ∧ ∃ K : ℝ, 0 < K ∧
      (∀ v : RV d, ∀ k : ℕ, ‖residual (realOp M) m v k‖ ≤ K*g^k*‖v‖) ∧
      ∀ v : RV d, v ≠ 0 → rootFactor (residual (realOp M) m v) v ≤ g) ∧
    ∃ L : ℕ, 0 < L ∧ ∀ v : RV d, ∀ k : ℕ,
      ‖residual (realOp M) m v (k+L)‖ ≤ (1/2:ℝ)*(matrixW M)^L*‖residual (realOp M) m v k‖ := by
  obtain ⟨C⟩ := ando_at_matrixW M hw
  have ho := fun h => hno (phaseMoments_of_orbitMoments M h)
  simpa only [smul_smul,mul_inv_cancel₀ hw.ne',one_smul] using
    boundary_uniform_of_no_orbit C hw hw1 ho

/-- The numerical-radius boundary criterion for ordinary, undamped, fixed
memory AA. The left-hand side is a single bound applying to every nonzero start. -/
theorem matrix_boundary_strict_iff (M : Matrix (Fin d) (Fin d) ℝ) (hw : 0 < matrixW M)
    (hw1 : matrixW M < 1) (m : ℕ) (_hm : 1 ≤ m) :
    (∃ g : ℝ, 0 < g ∧ g < matrixW M ∧
      ∀ v : RV d, v ≠ 0 → rootFactor (residual (realOp M) m v) v ≤ g) ↔
    ¬ PhaseMoments (normComplex M) (matrixW M) m := by
  constructor
  · rintro ⟨g,_,hgw,hg⟩ hp
    obtain ⟨v,hv,_,_,hf⟩ := matrix_boundary_attains M hw m hp
    have hv0 : v ≠ 0 := by intro h; simp [h] at hv
    exact (not_lt_of_ge (hf ▸ hg v hv0)) hgw
  · intro h
    obtain ⟨⟨g,hg,hgw,_,_,_,hr⟩,_⟩ := matrix_boundary_uniform M hw hw1 m h
    exact ⟨g,hg,hgw,hr⟩

/-- The same criterion with the literal supremum of limsup root factors. -/
theorem matrix_boundary_sup_iff (M : Matrix (Fin d) (Fin d) ℝ) (hw : 0 < matrixW M)
    (hw1 : matrixW M < 1) (m : ℕ) (hm : 1 ≤ m) :
    matrixWorst M m < matrixW M ↔ ¬ PhaseMoments (normComplex M) (matrixW M) m := by
  constructor
  · intro h hp
    obtain ⟨v,hv,_,_,hf⟩ := matrix_boundary_attains M hw m hp
    have hv0 : v ≠ 0 := by intro h; simp [h] at hv
    exact h.ne (matrixWorst_eq_of_attain M hw m v hv0 hf)
  · intro h
    obtain ⟨g,hg,hgw,hr⟩ := (matrix_boundary_strict_iff M hw hw1 m hm).mpr h
    exact (matrixWorst_le_of_uniform M m hg.le hr).trans_lt hgw

/-- On the complementary side the supremum is a maximum attained by a single
real trajectory. -/
theorem matrix_boundary_sup_eq (M : Matrix (Fin d) (Fin d) ℝ) (hw : 0 < matrixW M)
    (m : ℕ) (h : PhaseMoments (normComplex M) (matrixW M) m) :
    matrixWorst M m = matrixW M := by
  obtain ⟨v,hv,_,_,hf⟩ := matrix_boundary_attains M hw m h
  exact matrixWorst_eq_of_attain M hw m v (by intro h; simp [h] at hv) hf

#print axioms phaseMoments_iff_orbitMoments
#print axioms matrix_boundary_attains
#print axioms matrix_boundary_uniform
#print axioms matrix_boundary_strict_iff
#print axioms matrix_boundary_sup_iff
#print axioms matrix_boundary_sup_eq
end
end Anderson.General
