import Anderson.Iteration
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LiminfLimsup

open Filter Topology

namespace Anderson

noncomputable section

def rho : ℝ := w * eta ^ (1/4 : ℝ)
def rateSq : ℝ := rho^2

theorem rho_pos : 0 < rho :=
  mul_pos (by norm_num [w]) (Real.rpow_pos_of_pos (by norm_num [eta]) _)

theorem rho_lt_w : rho < w := by
  have h := Real.rpow_lt_one (show 0 ≤ eta by norm_num [eta])
    (show eta < 1 by norm_num [eta]) (show (0 : ℝ) < 1/4 by norm_num)
  unfold rho
  nlinarith only [h]

theorem rateSq_pos : 0 < rateSq := by
  unfold rateSq
  exact pow_pos rho_pos _

theorem rateSq_le_one : rateSq ≤ 1 := by
  unfold rateSq
  have h : rho < 1 := lt_trans rho_lt_w (by norm_num [w])
  nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 1 + rho by linarith [rho_pos])]

theorem rateSq_sq : rateSq^2 = eta*w^4 := by
  have h : (eta ^ (1/4 : ℝ)) ^ (4 : ℕ) = eta := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num [eta])]
    norm_num
  unfold rateSq rho
  calc
    _ = (eta ^ (1/4 : ℝ)) ^ (4 : ℕ) * w^4 := by ring
    _ = _ := by rw [h]

theorem energy_nonneg (v : V) : 0 ≤ energy v := by unfold energy; positivity

theorem energy_geometric (r₀ : V) (n : ℕ) :
    energy (projected r₀ n) ≤ rateSq^n * (energy r₀ / rateSq) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · change energy r₀ ≤ rateSq^0 * (energy r₀ / rateSq)
      rw [pow_zero, one_mul, le_div_iff₀ rateSq_pos]
      nlinarith only [mul_le_mul_of_nonneg_left rateSq_le_one (energy_nonneg r₀)]
    rcases n with _ | n
    · simp only [Nat.zero_add, pow_one]
      rw [mul_comm rateSq, div_mul_cancel₀ _ rateSq_pos.ne']
      have h := energy_step r₀ 0
      change energy (projected r₀ 1) ≤ w^2 * energy r₀ at h
      have hf := mul_le_mul_of_nonneg_right (show w^2 ≤ 1 by norm_num [w]) (energy_nonneg r₀)
      linarith only [h,hf]
    · have hs := energy_step₂ r₀ n
      rw [← rateSq_sq] at hs
      have hp := mul_le_mul_of_nonneg_left (ih n (by omega)) (sq_nonneg rateSq)
      calc
        _ ≤ rateSq^2 * energy (projected r₀ n) := hs
        _ ≤ rateSq^2 * (rateSq^n * (energy r₀ / rateSq)) := hp
        _ = _ := by rw [pow_add]; ring

def uniformC : ℝ := 1 + Real.sqrt (2*w^2/rateSq^2)
def eNorm (v : V) : ℝ := Real.sqrt (normSq v)

theorem uniformC_ge_one : 1 ≤ uniformC := by
  unfold uniformC
  linarith [Real.sqrt_nonneg (2*w^2/rateSq^2)]

theorem residual_norm_bound (r₀ : V) (n : ℕ) :
    eNorm (residual r₀ n) ≤ uniformC * rho^n * eNorm r₀ := by
  cases n with
  | zero =>
    simp only [pow_zero, mul_one]
    change eNorm r₀ ≤ uniformC * eNorm r₀
    have h := mul_le_mul_of_nonneg_right uniformC_ge_one (Real.sqrt_nonneg (normSq r₀))
    simpa [eNorm] using h
  | succ n =>
    have hstart := energy_le r₀
    have hproj := energy_geometric r₀ n
    have hrate := rateSq_pos
    have hmain :
        normSq (residual r₀ (n+1)) ≤
          (2*w^2/rateSq^2) * rateSq^(n+1) * normSq r₀ := by
      rw [residual_succ, W, normSq_smul]
      calc
        _ ≤ w^2 * ((2/3)*energy (projected r₀ n)) :=
          mul_le_mul_of_nonneg_left (A_normSq_le _) (sq_nonneg w)
        _ ≤ w^2 * ((2/3)*(rateSq^n * (energy r₀ / rateSq))) := by
          gcongr
        _ ≤ w^2 * ((2/3)*(rateSq^n * ((3 * normSq r₀) / rateSq))) := by
          gcongr
        _ = _ := by rw [pow_succ]; field_simp [rateSq_pos.ne']; ring
    have hrho := rho_pos
    have hsq : rateSq^(n+1) = (rho^(n+1))^2 := by
      unfold rateSq; rw [← pow_mul, ← pow_mul, mul_comm]
    unfold eNorm
    apply le_trans (Real.sqrt_le_sqrt hmain)
    rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have h := mul_le_mul_of_nonneg_right
      (show Real.sqrt (2*w^2/rateSq^2) ≤ uniformC by unfold uniformC; linarith)
      (show 0 ≤ rho^(n+1) * Real.sqrt (normSq r₀) by positivity)
    simpa [mul_assoc] using h

/-- Upper bound for the asymptotic root factor of the actual four-dimensional residual. -/
theorem residual_limsup (r₀ : V) (h₀ : r₀ ≠ zero) :
    Filter.limsup (fun n : ℕ =>
      (eNorm (residual r₀ n) / eNorm r₀) ^ ((n : ℝ)⁻¹)) atTop ≤ rho := by
  have hn0 : 0 < eNorm r₀ := by
    apply Real.sqrt_pos_of_pos
    exact lt_of_le_of_ne (normSq_nonneg r₀) (Ne.symm (mt (normSq_zero_iff r₀).mp h₀))
  have hrho := rho_pos
  have hc : 0 < uniformC := lt_of_lt_of_le zero_lt_one uniformC_ge_one
  let u := fun n : ℕ => (eNorm (residual r₀ n) / eNorm r₀) ^ ((n : ℝ)⁻¹)
  let g := fun n : ℕ => uniformC ^ ((n : ℝ)⁻¹) * rho
  have hnn : ∀ n, 0 ≤ u n := by intro n; dsimp [u,eNorm]; positivity
  have hle : u ≤ᶠ[atTop] g := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hdiv := (div_le_iff₀ hn0).mpr (residual_norm_bound r₀ n)
    have hr := Real.rpow_le_rpow (show 0 ≤ eNorm (residual r₀ n) / eNorm r₀ by
      unfold eNorm; positivity) hdiv (inv_nonneg.mpr np.le)
    dsimp only [u,g]
    apply le_trans hr
    rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_natCast rho n,
      ← Real.rpow_mul rho_pos.le, mul_inv_cancel₀ np.ne', Real.rpow_one]
  have ht : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto g atTop (𝓝 rho) := by
    have h0 : ContinuousAt (fun x : ℝ => uniformC ^ x) 0 :=
      Real.continuousAt_const_rpow hc.ne'
    have h := h0.tendsto.comp ht
    simpa [g, Real.rpow_zero] using h.mul_const rho
  rw [← hlim.limsup_eq]
  exact Filter.limsup_le_limsup hle (Filter.isCoboundedUnder_le_of_le atTop hnn)
    hlim.isBoundedUnder_le

theorem anderson_four_dimensional (r₀ : V) (h₀ : r₀ ≠ zero) :
    Filter.limsup (fun n : ℕ =>
      (eNorm (residual r₀ n) / eNorm r₀) ^ ((n : ℝ)⁻¹)) atTop ≤
      (18/25 : ℝ) * (32/33 : ℝ) ^ (1/4 : ℝ) ∧
    (18/25 : ℝ) * (32/33 : ℝ) ^ (1/4 : ℝ) < 18/25 :=
  ⟨residual_limsup r₀ h₀, rho_lt_w⟩

#print axioms anderson_four_dimensional

end
end Anderson
