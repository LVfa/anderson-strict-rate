import Anderson.BoundaryCompact
import Anderson.BoundaryFixedBlock

open Filter Topology
namespace Anderson.General
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A : H →L[ℝ] H} {w : ℝ} {m : ℕ}

/-- Projection to the affine window has norm at most that of its newest point. -/
private theorem newest_norm_bound (f : Fin (m+1) → H) : ‖mix f‖ ≤ ‖f 0‖ := by
  let s := affineSpan ℝ (Set.range f)
  have hm : f 0 ∈ s := subset_affineSpan ℝ _ ⟨0, rfl⟩
  have hh := (EuclideanGeometry.dist_orthogonalProjection_eq_infDist s (0:H)).le.trans
    (Metric.infDist_le_dist_of_mem hm)
  simpa only [mix, s, dist_zero_left] using hh

variable [FiniteDimensional ℝ H]

/-- Excluding a stationary orbit gives the same strict rate for all initial
residuals, a geometric envelope starting at zero, and a raw-residual block
with a common length and gain valid at every index. -/
theorem boundary_uniform_of_no_orbit (C : Ando A) (hw : 0 < w) (hw1 : w < 1)
    (hno : ¬ OrbitMoments A w m) :
    (∃ g : ℝ, 0 < g ∧ g < w ∧ ∃ K : ℝ, 0 < K ∧
      (∀ (r₀ : H) (k : ℕ), ‖residual (w • A) m r₀ k‖ ≤ K*g^k*‖r₀‖) ∧
      ∀ r₀ : H, r₀ ≠ 0 → rootFactor (residual (w • A) m r₀) r₀ ≤ g) ∧
    ∃ L : ℕ, 0 < L ∧ ∀ (r₀ : H) (k : ℕ),
      ‖residual (w • A) m r₀ (k+L)‖ ≤ (1/2:ℝ)*w^L*‖residual (w • A) m r₀ k‖ := by
  let N := m + Module.finrank ℝ H + 3
  have hN : 0 < N := by dsimp [N]; omega
  obtain ⟨η, hη, hη1, hb⟩ := boundary_block_at_dimension C hw hw1 hno
  have hiter (u : ℕ → H) (hu : WindowRules A w m u) (k j : ℕ) :
      C.energy (u (k+N*j)) ≤ η^j * C.energy (u k) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, pow_succ']
      exact (hb u hu _).trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left ih hη.le)
  constructor
  · let d := η ^ ((2*(N:ℝ))⁻¹)
    have hNr : (0:ℝ) < N := by exact_mod_cast hN
    have hd : 0 < d := Real.rpow_pos_of_pos hη _
    have hd1 : d < 1 := Real.rpow_lt_one hη.le hη1 (by positivity)
    have heq : (d^N)^2 = η := by
      rw [← pow_mul]
      dsimp [d]
      rw [← Real.rpow_mul_natCast hη.le]
      push_cast
      rw [show (2*(N:ℝ))⁻¹ * ((N:ℝ)*2) = 1 by field_simp, Real.rpow_one]
    have hK : 1 ≤ 2/d^N := by
      apply (le_div_iff₀ (pow_pos hd N)).mpr
      rw [one_mul]
      exact (pow_le_one₀ hd.le hd1.le).trans (by norm_num)
    have henv (r₀ : H) (n : ℕ) : ‖residual (w • A) m r₀ n‖ ≤ (2/d^N)*(w*d)^n*‖r₀‖ := by
      cases n with
      | zero =>
        simp only [residual.eq_1, pow_zero, mul_one]
        simpa using mul_le_mul_of_nonneg_right hK (norm_nonneg r₀)
      | succ n =>
        let u := scaled A w m r₀
        have hu := ordinary_rules A w hw m r₀
        have hstart : u 0 = r₀ := by simp [u, scaled, mixed_zero]
        let j := n/N
        have hdecomp := Nat.mod_add_div n N
        have hrem := Nat.mod_lt n hN
        have hle : N*j ≤ n := by dsimp [j]; omega
        have hle' : n+1 ≤ N+N*j := by dsimp [j]; omega
        have he₀ : C.energy (u (N*j)) ≤ η^j * C.energy (u 0) := by
          simpa only [Nat.zero_add] using hiter u hu 0 j
        have he := (hu.antitone C hle).trans he₀
        have heta : η^j = (d^(N*j))^2 := by rw [← heq, ← pow_mul, ← pow_mul]; ring_nf
        change C.energy (u n) ≤ _ at he
        rw [hstart, heta] at he
        have himg := C.image_sq (u n)
        have hinit := C.energy_le r₀
        have hsq : ‖A (u n)‖ ≤ 2*d^(N*j)*‖r₀‖ := by
          apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
          have hh := mul_le_mul_of_nonneg_left hinit (sq_nonneg (d^(N*j)))
          nlinarith only [he, himg, hh]
        have hpow : d^(N*j) ≤ d^(n+1)/d^N := by
          apply (le_div_iff₀ (pow_pos hd N)).mpr
          rw [← pow_add, Nat.add_comm (N*j)]
          exact pow_le_pow_of_le_one hd.le hd1.le hle'
        rw [residual_scaled A w hw, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hw _)]
        calc
          _ ≤ w^(n+1) * (2*d^(N*j)*‖r₀‖) := mul_le_mul_of_nonneg_left hsq (pow_nonneg hw.le _)
          _ ≤ w^(n+1) * (2*(d^(n+1)/d^N)*‖r₀‖) := by gcongr
          _ = _ := by rw [mul_pow]; ring
    exact ⟨w*d, mul_pos hw hd, by simpa using mul_lt_mul_of_pos_left hd1 hw,
      2/d^N, zero_lt_one.trans_le hK, henv, fun r₀ hr₀ =>
        root_of_envelope hr₀ hK (mul_pos hw hd) (henv r₀)⟩
  · have hsmall := (tendsto_pow_atTop_nhds_zero_of_lt_one hη.le hη1).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/16)
    obtain ⟨j, hj⟩ := hsmall.exists
    refine ⟨N*j+1, by omega, ?_⟩
    intro r₀ k
    let u := scaled A w m r₀
    have henergy := hiter u (ordinary_rules A w hw m r₀) k j
    have hstart := C.energy_le (u k)
    have hbound := C.image_sq (u (k+N*j))
    have hfinal : ‖A (u (k+N*j))‖ ≤ (1/2:ℝ)*‖u k‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      have h₁ := mul_le_mul_of_nonneg_left hstart (pow_nonneg hη.le j)
      have h₂ := mul_le_mul_of_nonneg_right hj.le (sq_nonneg ‖u k‖)
      nlinarith only [henergy, hbound, h₁, h₂]
    have hrestore : w^k*‖u k‖ ≤ ‖residual (w • A) m r₀ k‖ := by
      have hn := congrArg norm (restore_mixed A w hw m r₀ k)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hw _)] at hn
      exact hn.trans_le (newest_norm_bound (fun t : Fin (m+1) => residual (w • A) m r₀ (k-t.val)))
    rw [← Nat.add_assoc, residual_scaled A w hw, norm_smul, Real.norm_eq_abs,
      abs_of_pos (pow_pos hw _)]
    change w^(k+N*j+1) * ‖A (u (k+N*j))‖ ≤ _
    calc
      _ ≤ w^(k+N*j+1)*((1/2:ℝ)*‖u k‖) := mul_le_mul_of_nonneg_left hfinal (pow_nonneg hw.le _)
      _ = ((1/2:ℝ)*w^(N*j+1))*(w^k*‖u k‖) := by rw [Nat.add_assoc k, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrestore (by positivity)

#print axioms boundary_uniform_of_no_orbit

end
end Anderson.General
