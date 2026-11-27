import Anderson.Asymptotic

namespace Anderson

/-- The residual and the projected residual each repeat after four steps
up to the displayed positive rational scalar. The input is in reordered coordinates. -/
theorem rational_four_cycle (n : ℕ) :
    let x : V := ⟨1,1,0,0⟩
    let c : ℝ := 6561/441250
    state x (n+4) = (smul c (state x n).1, smul c (state x n).2) := by
  let x : V := ⟨1,1,0,0⟩
  let z (a b : ℝ) : V := ⟨a,b,0,0⟩
  let step (s : V × V) : V × V := (W s.2, trial (W s.2) s.1)
  have hs (n : ℕ) : state x (n+1) = step (state x n) := rfl
  have h0 : state x 0 = (z 1 1,z 1 1) := rfl
  have h1 : state x 1 = (z (9/25) (-9/25),z (153/353) (-72/353)) := by
    rw [hs 0,h0]
    ext <;> norm_num [step,z,W,A,coefficient,sub,add,smul,normSq,dot,w,trial]
  have h2 : state x 2 = (z (1377/8825) (648/8825),z (1377/8825) (648/8825)) := by
    rw [hs 1,h1]
    ext <;> norm_num [step,z,W,A,coefficient,sub,add,smul,normSq,dot,w,trial]
  have h3 : state x 3 =
      (z (12393/220625) (-5832/220625),z (729/17650) (-729/17650)) := by
    rw [hs 2,h2]
    ext <;> norm_num [step,z,W,A,coefficient,sub,add,smul,normSq,dot,w,trial]
  have h4 : state x 4 =
      (z (6561/441250) (6561/441250),z (6561/441250) (6561/441250)) := by
    rw [hs 3,h3]
    ext <;> norm_num [step,z,W,A,coefficient,sub,add,smul,normSq,dot,w,trial]
  let c : ℝ := 6561/441250
  have hc : c ≠ 0 := by norm_num [c]
  have hW (u : V) : W (smul c u) = smul c (W u) := by ext <;> simp [W,A,smul] <;> ring
  have hsub (u v : V) : sub (smul c u) (smul c v) = smul c (sub u v) := by
    ext <;> simp [sub,add,smul] <;> ring
  have hcoeff (u v : V) : coefficient (smul c u) (smul c v) = coefficient u v := by
    simp only [coefficient,hsub,dot_smul_left,dot_smul_right,normSq_smul]
    rw [show c*(c * dot u (sub u v))=c^2 * dot u (sub u v) by ring]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)
  have hproj (u v : V) : trial (smul c u) (smul c v) = smul c (trial u v) := by
    unfold trial
    rw [hcoeff,hsub]
    ext <;> simp [sub,add,smul] <;> ring
  change state x (n+4) = (smul c (state x n).1,smul c (state x n).2)
  induction n with
  | zero => rw [Nat.zero_add,h4,h0]; ext <;> norm_num [c,z,smul]
  | succ n ih =>
    rw [show n+1+4=n+4+1 by omega, hs (n+4),ih,hs n]
    simp [step,hW,hproj]

/-- A decimal bracket checked only by rational arithmetic after taking fourth powers. -/
theorem rate_fourth_power_bracket :
    (7144823520490/10^13 : ℝ)^4 < (18/25:ℝ)^4*(32/33) ∧
    (18/25:ℝ)^4*(32/33) < (7144823520491/10^13:ℝ)^4 := by norm_num

#print axioms rational_four_cycle
#print axioms rate_fourth_power_bracket
end Anderson
