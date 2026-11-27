import Anderson.GeneralFourier

open Filter Topology
namespace Anderson.General
noncomputable section
variable {d : ℕ}

/-- Algebraic spectrum of the complexified operator equals that of the entrywise
complexified matrix, including in dimension zero. -/
theorem matrixRho_eq (M : Matrix (Fin d) (Fin d) ℝ) :
    matrixRho M = spectralRadius ℂ (M.map (fun t : ℝ => (t:ℂ))) := by
  have hs : spectrum ℂ (complexOp M) = spectrum ℂ (M.map (fun t : ℝ => (t:ℂ))) :=
    AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)) _
  simp only [matrixRho,spectralRadius_eq_of_unital,hs]

theorem ando_at_matrixW (M : Matrix (Fin d) (Fin d) ℝ) (h : 0 < matrixW M) :
    Nonempty (Ando ((matrixW M)⁻¹ • realOp M)) :=
  ando_of_action_nonneg (action_nonneg_of_num M h)

/-- Every finite real matrix with rho(W) < w(W) < 1 has a single strictly
better asymptotic residual bound for ordinary AA(m), for each fixed m ≥ 1. -/
theorem matrix_AA_strict (M : Matrix (Fin d) (Fin d) ℝ)
    (hr : spectralRadius ℂ (M.map (fun t : ℝ => (t:ℂ))) < ENNReal.ofReal (matrixW M))
    (hw1 : matrixW M < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ g : ℝ, 0 < g ∧ g < matrixW M ∧ ∀ r₀ : RV d, r₀ ≠ 0 →
      rootFactor (residual (realOp M) m r₀) r₀ ≤ g := by
  rw [← matrixRho_eq] at hr
  have hw : 0 < matrixW M := by
    by_contra! hh
    rw [ENNReal.ofReal_eq_zero.mpr hh] at hr
    exact (not_lt_of_ge (by positivity)) hr
  obtain ⟨C⟩ := ando_at_matrixW M hw
  simpa only [smul_smul,mul_inv_cancel₀ hw.ne',one_smul] using
    general_of_certificate C hw hw1 hm (power_from_spectrum M hw hr)


/-- The actual indices retained by the recursion, including the startup window. -/
theorem window_indices {H : Type*} (r : ℕ → H) (m n : ℕ) :
    Set.range (fun j : Fin (m+1) => r (n-j.val)) = r '' Set.Icc (n-m) n := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨n-j.val,⟨by omega,by omega⟩,rfl⟩
  · rintro ⟨i,⟨hl,hh⟩,rfl⟩
    refine ⟨⟨n-i,by omega⟩,?_⟩
    change r (n-(n-i)) = r i
    exact congrArg r (by omega)

/-- Ordinary initialization is the unaccelerated transformation of the starting residual. -/
theorem residual_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : H →L[ℝ] H) (m : ℕ) (r₀ : H) : residual W m r₀ 1 = W r₀ := by
  rw [show (1:ℕ)=0+1 by rfl,residual_succ,mixed_zero]

/-- The limsup convention agrees with stopping upon the first zero residual. -/
theorem rootFactor_of_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : H →L[ℝ] H) (m : ℕ) (r₀ : H) {k : ℕ} (hk : residual W m r₀ k = 0) :
    rootFactor (residual W m r₀) r₀ = 0 := by
  have h : (fun n : ℕ => (‖residual W m r₀ n‖ / ‖r₀‖) ^ ((n:ℝ)⁻¹)) =ᶠ[atTop]
      (fun _ => (0:ℝ)) := by
    filter_upwards [eventually_ge_atTop (max k 1)] with n hn
    have hk' : k ≤ n := (le_max_left _ _).trans hn
    have hpos : (0:ℝ) < n := by exact_mod_cast ((le_max_right _ _).trans hn : 1 ≤ n)
    have hz := residual_zero_absorbing W m r₀ hk (n-k)
    rw [Nat.add_sub_of_le hk'] at hz
    simp [hz,Real.zero_rpow (inv_ne_zero hpos.ne')]
  simpa [rootFactor] using limsup_congr h

private theorem mixed_le_residual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : H →L[ℝ] H) (m : ℕ) (x : H) (k : ℕ) :
    ‖mixed W m x k‖ ≤ ‖residual W m x k‖ := by
  let y := mixed W m x k
  have hh := mix_orth (fun j : Fin (m+1) => residual W m x (k-j.val)) 0
  change inner ℝ y (residual W m x k) = inner ℝ y y at hh
  have h := real_inner_le_norm y (residual W m x k)
  rw [hh,real_inner_self_eq_norm_sq] at h
  by_cases hz : ‖y‖=0
  · change ‖y‖ ≤ _; rw [hz]; exact norm_nonneg _
  exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp
    (by simpa [sq] using h)

/-- A common Euclidean residual block, valid at every index and for every start. -/
theorem matrix_AA_residual_block (M : Matrix (Fin d) (Fin d) ℝ)
    (hr : spectralRadius ℂ (M.map (fun t : ℝ => (t:ℂ))) < ENNReal.ofReal (matrixW M))
    (hw1 : matrixW M < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ L : ℕ, 0 < L ∧ ∀ r₀ : RV d, ∀ k,
      ‖residual (realOp M) m r₀ (k+L)‖ ≤ (1/2:ℝ)*(matrixW M)^L*‖residual (realOp M) m r₀ k‖ := by
  let w := matrixW M
  let A := w⁻¹ • realOp M
  rw [← matrixRho_eq] at hr
  have hw : 0 < w := by
    by_contra! hh
    rw [ENNReal.ofReal_eq_zero.mpr hh] at hr
    exact (not_lt_of_ge (by positivity)) hr
  obtain ⟨C⟩ := ando_at_matrixW M hw
  obtain ⟨N,hN,η,hη,hη1,hb⟩ := uniform_block C hw hw1 hm (power_from_spectrum M hw hr)
  have hsmall := (tendsto_pow_atTop_nhds_zero_of_lt_one hη.le hη1).eventually_lt_const
    (by norm_num : (0:ℝ)<1/16)
  obtain ⟨j,hj⟩ := hsmall.exists
  refine ⟨N*j+1,by omega,?_⟩
  intro r₀ k
  let u := scaled A w m r₀
  have hu := ordinary_rules A w hw m r₀
  have he (i : ℕ) : C.energy (u (k+N*i)) ≤ η^i * C.energy (u k) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,pow_succ']
      exact (hb u hu _).trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left ih hη.le)
  have henergy := he j
  have hstart := C.energy_le (u k)
  have hbound := C.image_sq (u (k+N*j))
  have hfinal : ‖A (u (k+N*j))‖ ≤ (1/2:ℝ)*‖u k‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have h₁ := mul_le_mul_of_nonneg_left hstart (pow_nonneg hη.le j)
    have h₂ := mul_le_mul_of_nonneg_right hj.le (sq_nonneg ‖u k‖)
    nlinarith only [henergy,hbound,h₁,h₂]
  have hW : w • A = realOp M := by simp [A,smul_smul, hw.ne']
  have hrestore : w^k*‖u k‖ ≤ ‖residual (w • A) m r₀ k‖ := by
    have hn := congrArg norm (restore_mixed A w hw m r₀ k)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hw _)] at hn
    exact hn.trans_le (mixed_le_residual _ _ _ _)
  rw [← hW,← Nat.add_assoc,residual_scaled A w hw,norm_smul,Real.norm_eq_abs,
    abs_of_pos (pow_pos hw _)]
  change w^(k+N*j+1) * ‖A (u (k+N*j))‖ ≤ _
  calc
    _ ≤ w^(k+N*j+1)*((1/2:ℝ)*‖u k‖) := mul_le_mul_of_nonneg_left hfinal (pow_nonneg hw.le _)
    _ = ((1/2:ℝ)*w^(N*j+1))*(w^k*‖u k‖) := by rw [Nat.add_assoc k,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrestore (by positivity)

/-- Theorem 1 of the manuscripts. The bounds on all indices and on the root
factor use the same g. The residual block is uniform at every index. -/
theorem matrix_AA_uniform (M : Matrix (Fin d) (Fin d) ℝ)
    (hr : spectralRadius ℂ (M.map (fun t : ℝ => (t:ℂ))) < ENNReal.ofReal (matrixW M))
    (hw1 : matrixW M < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ g K : ℝ, ∃ L : ℕ, 0 < g ∧ g < matrixW M ∧ 1 ≤ K ∧ 0 < L ∧
      (∀ (r₀ : RV d) (k : ℕ), ‖residual (realOp M) m r₀ k‖ ≤ K*g^k*‖r₀‖) ∧
      (∀ (r₀ : RV d) (k : ℕ), ‖residual (realOp M) m r₀ (k+L)‖ ≤
        (1/2:ℝ)*(matrixW M)^L*‖residual (realOp M) m r₀ k‖) ∧
      (∀ r₀ : RV d, r₀ ≠ 0 → rootFactor (residual (realOp M) m r₀) r₀ ≤ g) := by
  obtain ⟨L,hL,hblock⟩ := matrix_AA_residual_block M hr hw1 m hm
  rw [← matrixRho_eq] at hr
  have hw : 0 < matrixW M := by
    by_contra! hz
    rw [ENNReal.ofReal_eq_zero.mpr hz] at hr
    exact (not_lt_of_ge (by positivity)) hr
  obtain ⟨C⟩ := ando_at_matrixW M hw
  obtain ⟨g,hg,hgw,K,hK,henv⟩ :=
    envelope_of_certificate C hw hw1 hm (power_from_spectrum M hw hr)
  simp only [smul_smul,mul_inv_cancel₀ hw.ne',one_smul] at henv
  exact ⟨g,K,L,hg,hgw,hK,hL,henv,hblock,
    fun r₀ h₀ => root_of_envelope h₀ hK hg (henv r₀)⟩

#print axioms matrix_AA_uniform
#print axioms rootFactor_of_zero
#print axioms matrix_AA_residual_block

#print axioms matrix_AA_strict
end
end Anderson.General
