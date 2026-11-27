import Anderson.GeneralRun
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LiminfLimsup

open Filter Topology
namespace Anderson.General
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

def rootFactor (r : ℕ → H) (r₀ : H) :=
  limsup (fun n : ℕ => (‖r n‖ / ‖r₀‖) ^ ((n : ℝ)⁻¹)) atTop

private theorem root_bound {r : ℕ → H} {r₀ : H} {K g : ℝ} (hx : r₀ ≠ 0)
    (hK : 0 < K) (hg : 0 < g) (hb : ∀ n, ‖r (n+1)‖ ≤ K*g^(n+1)*‖r₀‖) :
    rootFactor r r₀ ≤ g := by
  let f (n : ℕ) := (‖r n‖/‖r₀‖)^((n:ℝ)⁻¹)
  let b (n : ℕ) := K^((n:ℝ)⁻¹)*g
  have hle : f ≤ᶠ[atTop] b := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hj : (0:ℝ)< (j+1:ℕ) := by positivity
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ ‖r (j+1)‖/‖r₀‖)
      ((div_le_iff₀ (norm_pos_iff.mpr hx)).mpr (hb j)) (inv_nonneg.mpr hj.le)
    refine hh.trans ?_
    rw [Real.mul_rpow hK.le (by positivity),← Real.rpow_natCast g (j+1),
      ← Real.rpow_mul hg.le,mul_inv_cancel₀ hj.ne',Real.rpow_one]
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto b atTop (𝓝 g) := by
    have h₀ : ContinuousAt (fun z : ℝ => K^z) 0 := Real.continuousAt_const_rpow hK.ne'
    simpa [b] using (h₀.tendsto.comp ht).mul_const g
  change limsup f atTop ≤ g
  rw [← hlim.limsup_eq]
  exact Filter.limsup_le_limsup hle
    (Filter.isCoboundedUnder_le_of_le atTop (fun n => by dsimp [f]; positivity : ∀ n, 0 ≤ f n))
    hlim.isBoundedUnder_le

/-- A strict common factor for the actual affine-projection iteration.
Both auxiliary hypotheses refer only to A, independently of the start. -/
theorem envelope_of_certificate {A : H →L[ℝ] H} (C : Ando A) {w : ℝ}
    (hw : 0 < w) (hw1 : w < 1) {m : ℕ} (hm : 1 ≤ m) (hp : ∃ p : ℕ, ‖A^p‖ < 1) :
    ∃ g : ℝ, 0 < g ∧ g < w ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ (r₀ : H) (n : ℕ), ‖residual (w • A) m r₀ n‖ ≤ K*g^n*‖r₀‖ := by
  obtain ⟨N,hN,η,hη,hη1,hb⟩ := uniform_block C hw hw1 hm hp
  let d := η ^ ((2*(N:ℝ))⁻¹)
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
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
  refine ⟨w*d,mul_pos hw hd,by simpa using mul_lt_mul_of_pos_left hd1 hw,2/d^N,hK,?_⟩
  intro r₀ n
  cases n with
  | zero =>
    simp only [residual.eq_1,pow_zero,mul_one]
    simpa using mul_le_mul_of_nonneg_right hK (norm_nonneg r₀)
  | succ n =>
    let u := scaled A w m r₀
    have hu := ordinary_rules A w hw m r₀
    have grant (j : ℕ) : C.energy (u (N*j)) ≤ η^j * C.energy (u 0) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.mul_succ,pow_succ']
        exact (hb u hu _).trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left ih hη.le)
    have hstart : u 0 = r₀ := by simp [u,scaled,mixed_zero]
    let j := n/N
    have hdecomp := Nat.mod_add_div n N
    have hrem := Nat.mod_lt n hN
    have hle : N*j ≤ n := by dsimp [j]; omega
    have hle' : n+1 ≤ N+N*j := by dsimp [j]; omega
    have he := (hu.antitone C hle).trans (grant j)
    have heta : η^j = (d^(N*j))^2 := by rw [← heq,← pow_mul,← pow_mul]; ring_nf
    change C.energy (u n) ≤ _ at he
    rw [hstart,heta] at he
    have himg := C.image_sq (u n)
    have hinit := C.energy_le r₀
    have hsq : ‖A (u n)‖ ≤ 2*d^(N*j)*‖r₀‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      have hh := mul_le_mul_of_nonneg_left hinit (sq_nonneg (d^(N*j)))
      nlinarith only [he,himg,hh]
    have hdN : 0 < d^N := pow_pos hd _
    have hpow : d^(N*j) ≤ d^(n+1)/d^N := by
      apply (le_div_iff₀ hdN).mpr
      rw [← pow_add, Nat.add_comm (N*j)]
      exact pow_le_pow_of_le_one hd.le hd1.le hle'
    rw [residual_scaled A w hw,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hw _)]
    calc
      _ ≤ w^(n+1) * (2*d^(N*j)*‖r₀‖) := mul_le_mul_of_nonneg_left hsq (pow_nonneg hw.le _)
      _ ≤ w^(n+1) * (2*(d^(n+1)/d^N)*‖r₀‖) := by gcongr
      _ = _ := by rw [mul_pow]; ring

theorem general_of_certificate {A : H →L[ℝ] H} (C : Ando A) {w : ℝ}
    (hw : 0 < w) (hw1 : w < 1) {m : ℕ} (hm : 1 ≤ m) (hp : ∃ p : ℕ, ‖A^p‖ < 1) :
    ∃ g : ℝ, 0 < g ∧ g < w ∧ ∀ r₀ : H, r₀ ≠ 0 →
      rootFactor (residual (w • A) m r₀) r₀ ≤ g := by
  obtain ⟨g,hg,hgw,K,hK,h⟩ := envelope_of_certificate C hw hw1 hm hp
  exact ⟨g,hg,hgw,fun r₀ hr₀ =>
    root_bound hr₀ (lt_of_lt_of_le zero_lt_one hK) hg (fun n => h r₀ (n+1))⟩

/-- The root estimate uses the same geometric factor as a uniform norm envelope. -/
theorem root_of_envelope {r : ℕ → H} {r₀ : H} {K g : ℝ} (hx : r₀ ≠ 0)
    (hK : 1 ≤ K) (hg : 0 < g) (hb : ∀ n, ‖r n‖ ≤ K*g^n*‖r₀‖) :
    rootFactor r r₀ ≤ g :=
  root_bound hx (lt_of_lt_of_le zero_lt_one hK) hg (fun n => hb (n+1))

#print axioms envelope_of_certificate
#print axioms general_of_certificate
end
end Anderson.General
