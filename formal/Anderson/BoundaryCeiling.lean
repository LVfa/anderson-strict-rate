import Anderson.BoundaryDefs

namespace Anderson.General
noncomputable section
variable {d : ℕ}

theorem normComplex_eigen_iff (M : Matrix (Fin d) (Fin d) ℝ)
    (hw : 0 < matrixW M) (z : ℂ) (v : CV d) :
    normComplex M v = z • v ↔ complexOp M v = ((matrixW M : ℂ)*z) • v := by
  have hn : ((matrixW M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  change (((matrixW M)⁻¹ : ℝ) : ℂ) • (complexOp M v) = z • v ↔ _
  rw [Complex.ofReal_inv]
  constructor
  · intro h
    simpa only [smul_smul, mul_inv_cancel₀ hn, one_smul] using
      congrArg (fun u : CV d => ((matrixW M : ℝ) : ℂ) • u) h
  · intro h
    rw [h,smul_smul,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

/-- The factor at the numerical radius is an unconditional ceiling, even
without a strict spectral-radius gap or an operator-norm contraction. -/
theorem matrix_boundary_ceiling (M : Matrix (Fin d) (Fin d) ℝ) (hw : 0 < matrixW M)
    (m : ℕ) (v : RV d) (hv : v ≠ 0) :
    rootFactor (residual (realOp M) m v) v ≤ matrixW M := by
  let w := matrixW M
  let A := w⁻¹ • realOp M
  have hW : w • A = realOp M := by simp [A,smul_smul,show w ≠ 0 from hw.ne']
  obtain ⟨C⟩ := ando_at_matrixW M hw
  let u := scaled A w m v
  have hu := ordinary_rules A w hw m v
  have hstart : u 0 = v := by simp [u,scaled,mixed_zero]
  apply root_of_envelope hv (K := 2) (by norm_num) hw
  intro k
  cases k with
  | zero => simpa only [residual.eq_1,pow_zero,mul_one] using
      (show ‖v‖ ≤ 2*‖v‖ by linarith [norm_nonneg v])
  | succ n =>
    have hle : C.energy (u n) ≤ C.energy v := by
      rw [← hstart]
      exact hu.antitone C (Nat.zero_le n)
    have hpow : ‖A (u n)‖ ≤ 2*‖v‖ := by
      have hi := C.image_sq (u n)
      have he := C.energy_le v
      change ‖A (u n)‖^2 ≤ _ at hi
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      nlinarith only [hi,hle,he]
    rw [← hW,residual_scaled A w hw,norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hw _)]
    change w^(n+1) * ‖A (u n)‖ ≤ 2*w^(n+1)*‖v‖
    calc
      _ ≤ w^(n+1) * (2*‖v‖) := mul_le_mul_of_nonneg_left hpow (pow_nonneg hw.le _)
      _ = _ := by ring

/-- Worst asymptotic residual factor over all nonzero real initial residuals. -/
def matrixWorst (M : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) : ℝ :=
  sSup {q : ℝ | ∃ v : RV d, v ≠ 0 ∧ q = rootFactor (residual (realOp M) m v) v}

theorem matrixWorst_le_of_uniform (M : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) {g : ℝ}
    (hg : 0 ≤ g) (h : ∀ v : RV d, v ≠ 0 → rootFactor (residual (realOp M) m v) v ≤ g) :
    matrixWorst M m ≤ g := by
  unfold matrixWorst
  let S := {q : ℝ | ∃ v : RV d, v ≠ 0 ∧ q = rootFactor (residual (realOp M) m v) v}
  change sSup S ≤ _
  by_cases hn : S.Nonempty
  · apply csSup_le hn
    rintro q ⟨v,hv,rfl⟩
    exact h v hv
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    exact hg

theorem matrixWorst_eq_of_attain (M : Matrix (Fin d) (Fin d) ℝ) (hw : 0 < matrixW M)
    (m : ℕ) (v : RV d) (hv : v ≠ 0) (hfactor : rootFactor (residual (realOp M) m v) v = matrixW M) :
    matrixWorst M m = matrixW M := by
  have hbound := matrix_boundary_ceiling M hw m
  apply le_antisymm (matrixWorst_le_of_uniform M m hw.le hbound)
  apply le_csSup
  · refine ⟨matrixW M, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hbound x hx
  · exact ⟨v,hv,hfactor.symm⟩

#print axioms normComplex_eigen_iff
#print axioms matrix_boundary_ceiling
#print axioms matrixWorst_eq_of_attain
end
end Anderson.General
