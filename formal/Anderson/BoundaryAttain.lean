import Anderson.BoundaryDefs

open Filter
open scoped RealInnerProductSpace
namespace Anderson.General
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The newest point of a residual window is its minimum-norm affine combination
when its inner product with every retained point equals its squared norm.
There is no rank or distinctness assumption on the window. -/
private theorem mix_eq_newest_of_inner {m : ℕ} (f : Fin (m+1) → H)
    (h : ∀ j, ⟪f 0, f j⟫ = ⟪f 0, f 0⟫) : mix f = f 0 := by
  unfold mix
  apply EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem.mpr
  refine ⟨subset_affineSpan ℝ _ ⟨0, rfl⟩, ?_⟩
  rw [vsub_eq_sub, zero_sub, Submodule.neg_mem_iff, direction_affineSpan,
    vectorSpan_range_eq_span_range_vsub_right ℝ f 0, Submodule.mem_orthogonal']
  let φ : H →ₗ[ℝ] ℝ := (innerSL ℝ (f 0)).toLinearMap
  have hker : Submodule.span ℝ (Set.range fun j => f j -ᵥ f 0) ≤ LinearMap.ker φ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change ⟪f 0, f j - f 0⟫ = 0
    rw [inner_sub_right, h j, sub_self]
  exact fun _ hx => hker hx

/-- Stationarity of the lag correlations and the first `m` moment identities
give an actual ordinary AA(m) trajectory attaining rate `w` at every step,
including all startup windows. -/
theorem orbitMoments_attain {A : H →L[ℝ] H} {w : ℝ} {m : ℕ}
    (hw : 0 < w) (h : OrbitMoments A w m) :
    ∃ v : H, ‖v‖ = 1 ∧
      (∀ k : ℕ, residual (w • A) m v k = w^k • (A^k) v) ∧
      (∀ k : ℕ, ‖residual (w • A) m v k‖ = w^k) ∧
      rootFactor (residual (w • A) m v) v = w := by
  obtain ⟨v, hv, hstat, hmom⟩ := h
  let u (k : ℕ) := (A^k) v
  let R (k : ℕ) := w^k • u k
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hdiag (k : ℕ) : ⟪u k, u k⟫ = 1 := by
    simpa only [u, Nat.add_zero, pow_zero, one_apply_eq_self, hvv] using hstat k 0
  have hgram {k i : ℕ} (hi : i ≤ k) (hgap : k-i ≤ m) : ⟪u k, u i⟫ = w^(k-i) := by
    by_cases heq : k = i
    · subst k
      rw [hdiag, Nat.sub_self, pow_zero]
    calc
      ⟪u k, u i⟫ = ⟪u i, u (i+(k-i))⟫ := by rw [Nat.add_sub_of_le hi, real_inner_comm]
      _ = ⟪v, u (k-i)⟫ := hstat i (k-i)
      _ = w^(k-i) := hmom (k-i) (by omega) hgap
  have hpair {k i : ℕ} (hi : i ≤ k) (hgap : k-i ≤ m) : ⟪R k, R i⟫ = ⟪R k, R k⟫ := by
    simp only [R, real_inner_smul_left, real_inner_smul_right]
    rw [hdiag, hgram hi hgap, mul_left_comm (w^i) (w^k), ← pow_add, Nat.add_sub_of_le hi, mul_one]
  have hwin (k : ℕ) : mix (fun j : Fin (m+1) => R (k-j.val)) = R k := by
    have hh := mix_eq_newest_of_inner (fun j : Fin (m+1) => R (k-j.val)) (by
      intro j
      simp only [Fin.val_zero, Nat.sub_zero]
      exact hpair (by omega) (by omega))
    simpa only [Fin.val_zero, Nat.sub_zero] using hh
  have hres (k : ℕ) : residual (w • A) m v k = R k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => simp [residual.eq_1, R, u]
      | succ k =>
        have hmix : mixed (w • A) m v k = R k := by
          unfold mixed
          calc
            _ = mix (fun j : Fin (m+1) => R (k-j.val)) :=
              congrArg mix (funext fun j => ih (k-j.val) (by omega))
            _ = R k := hwin k
        rw [residual_succ, hmix]
        change (w • A) (w^k • (A^k) v) = w^(k+1) • (A^(k+1)) v
        rw [smul_apply, map_smul, smul_smul, pow_succ' w, pow_succ' A]
        rfl
  have hnorm (k : ℕ) : ‖residual (w • A) m v k‖ = w^k := by
    have hsq := hdiag k
    rw [real_inner_self_eq_norm_sq] at hsq
    have hu : ‖u k‖ = 1 := by nlinarith [norm_nonneg (u k)]
    rw [hres]
    change ‖w^k • u k‖ = w^k
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hw k), hu, mul_one]
  refine ⟨v, hv, hres, hnorm, ?_⟩
  have hevent : (fun n : ℕ => (‖residual (w • A) m v n‖ / ‖v‖) ^ ((n:ℝ)⁻¹))
      =ᶠ[atTop] (fun _ => w) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [hnorm, hv, div_one, ← Real.rpow_natCast, ← Real.rpow_mul hw.le,
      mul_inv_cancel₀ hn', Real.rpow_one]
  simpa [rootFactor] using limsup_congr hevent

#print axioms orbitMoments_attain

end
end Anderson.General
