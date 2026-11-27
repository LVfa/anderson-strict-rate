import Anderson.Certificate

namespace Anderson
noncomputable section

def trial (r p : V) : V := sub r (smul (coefficient r p) (sub r p))
def state (r₀ : V) : Nat → V × V
  | 0 => (r₀, r₀)
  | n+1 =>
    let prev := state r₀ n
    let r := W prev.2
    (r, trial r prev.1)

def residual (r₀ : V) (n : Nat) : V := (state r₀ n).1
def projected (r₀ : V) (n : Nat) : V := (state r₀ n).2

theorem residual_succ (r₀ : V) (n : Nat) :
    residual r₀ (n+1) = W (projected r₀ n) := rfl
theorem projected_succ (r₀ : V) (n : Nat) :
    projected r₀ (n+1) = trial (residual r₀ (n+1)) (residual r₀ n) := rfl

theorem trial_affine (r p : V) :
    trial r p = add (smul (1-coefficient r p) r) (smul (coefficient r p) p) := by
  unfold trial
  ext <;> simp [sub, add, smul] <;> ring

theorem trial_dot_current (r p : V) : dot (trial r p) r = normSq (trial r p) := by
  let d := sub r p
  let t := coefficient r p
  have h : dot (trial r p) d = 0 := projection r p
  have he : dot (trial r p) r - normSq (trial r p) = t * dot (trial r p) d := by
    change dot (sub r (smul t d)) r - normSq (sub r (smul t d)) =
      t * dot (sub r (smul t d)) d
    simp only [normSq, dot, sub, add, smul]
    ring
  rw [h, mul_zero] at he
  linarith only [he]

theorem projected_dot_current (r₀ : V) (n : Nat) :
    dot (projected r₀ n) (residual r₀ n) = normSq (projected r₀ n) := by
  cases n with
  | zero => rfl
  | succ n => rw [projected_succ]; exact trial_dot_current _ _

theorem trial_zero (p : V) : trial zero p = zero := by
  ext <;> simp [trial, coefficient, normSq, dot, sub, add, smul, zero]

theorem W_zero : W zero = zero := by
  ext <;> simp [W, smul, A, zero]

theorem coefficient_at (r₀ : V) (n : Nat) :
    |coefficient (residual r₀ (n+1)) (residual r₀ n)| ≤ 25/8 := by
  rw [residual_succ]
  by_cases h : projected r₀ n = zero
  · rw [h, W_zero]
    norm_num [coefficient, dot, zero]
  · exact coefficient_bound _ _ (projected_dot_current r₀ n) h

theorem energy_smul (t : ℝ) (u : V) : energy (smul t u) = t^2 * energy u := by
  simp [energy, smul]
  ring

theorem nextProj_eq (r₀ : V) (n : Nat) :
    dot (projected r₀ (n+1)) (A (projected r₀ n)) =
      normSq (projected r₀ (n+1)) / w := by
  have h := projected_dot_current r₀ (n+1)
  rw [residual_succ, W, dot_smul_right] at h
  exact (eq_div_iff (by norm_num [w])).2 (by linarith only [h])

theorem energy_step (r₀ : V) (n : Nat) :
    energy (projected r₀ (n+1)) ≤ w^2 * energy (projected r₀ n) := by
  let u := projected r₀ n
  let v := smul (1/w) (projected r₀ (n+1))
  have hv : dot v (A u) = normSq v := by
    dsimp only [u,v]
    rw [dot_smul_left, normSq_smul, nextProj_eq]
    norm_num [w]
    ring
  have h := energy_identity u v hv
  have hp := loss_nonneg u v
  dsimp only [u,v] at h hp
  rw [energy_smul] at h
  norm_num [w] at *
  linarith only [h,hp]

theorem energy_step₂ (r₀ : V) (n : Nat) :
    energy (projected r₀ (n+2)) ≤ (eta*w^4) * energy (projected r₀ n) := by
  let u := projected r₀ n
  let v := smul (1/w) (projected r₀ (n+1))
  let s := smul (1/w^2) (projected r₀ (n+2))
  let t := coefficient (residual r₀ (n+2)) (residual r₀ (n+1))
  have huv : dot v (A u) = normSq v := by
    dsimp only [u,v]
    rw [dot_smul_left,normSq_smul,nextProj_eq]
    norm_num [w]
    ring
  have hvs : dot s (A v) = normSq s := by
    have hA : A v = smul (1/w) (A (projected r₀ (n+1))) := by
      dsimp only [v]
      ext <;> simp [A, smul] <;> ring
    rw [hA]
    dsimp only [s]
    rw [dot_smul_left,dot_smul_right,normSq_smul,nextProj_eq]
    norm_num [w]
    ring
  have hs : s = add (smul (1-t) (A v)) (smul (t/w) (A u)) := by
    dsimp only [s]
    rw [projected_succ r₀ (n+1), trial_affine]
    change smul (1/w^2) (add (smul (1-t) (residual r₀ (n+2)))
      (smul t (residual r₀ (n+1)))) = _
    rw [residual_succ r₀ (n+1), residual_succ r₀ n]
    dsimp only [v,u]
    ext <;> simp [A, W, smul, add] <;> norm_num [w] <;> ring
  have h := two_step u v s t huv hvs hs (coefficient_at r₀ (n+1))
  dsimp only [s,u] at h
  rw [energy_smul] at h
  norm_num [w,eta] at *
  linarith only [h]


/-- Coordinate-by-coordinate equality with the original B ⊕ (-B) convention.
The input and output order in this statement is (r₁,r₂,r₃,r₄). -/
theorem matrix_original (a b c d : ℝ) :
    W ⟨a,c,b,d⟩ =
      ⟨(9/25)*a+(18/25)*b, -(9/25)*c-(18/25)*d, (9/25)*b, -(9/25)*d⟩ := by
  ext <;> simp [W,A,smul,w] <;> ring

/-- A nonzero residual cannot arise from a collapsed affine window. -/
theorem window_nondegenerate (r₀ : V) (n : ℕ) (hn : residual r₀ (n+1) ≠ zero) :
    normSq (sub (residual r₀ (n+1)) (residual r₀ n)) ≠ 0 := by
  intro he
  let h := projected r₀ n
  have hnz : h ≠ zero := by
    intro hz
    apply hn
    rw [residual_succ, show projected r₀ n = zero from hz, W_zero]
  have heq := (normSq_zero_iff _).mp he
  have hd : dot h (sub (residual r₀ (n+1)) (residual r₀ n)) = 0 := by
    rw [heq]; simp [dot,zero]
  rw [dot_sub_right, residual_succ] at hd
  change dot h (W h) - dot h (residual r₀ n) = 0 at hd
  have hp : dot h (residual r₀ n) = normSq h := projected_dot_current r₀ n
  have hw := W_rayleigh h
  have nn : 0 < normSq h := lt_of_le_of_ne (normSq_nonneg h)
    (Ne.symm (mt (normSq_zero_iff h).mp hnz))
  norm_num [w] at hw
  linarith only [hd,hp,hw,nn]

theorem zero_residual_absorbing (r₀ : V) (n : ℕ) :
    residual r₀ n = zero → residual r₀ (n+1) = zero := by
  intro hz
  rw [residual_succ]
  cases n with
  | zero =>
    change r₀ = zero at hz
    change W r₀ = zero
    rw [hz,W_zero]
  | succ n =>
    rw [projected_succ,hz,trial_zero,W_zero]

end
end Anderson
