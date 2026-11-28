import Anderson.BoundaryRigidity

open Filter Topology
open scoped RealInnerProductSpace

namespace Anderson.General
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {A : H →L[ℝ] H} {w : ℝ} {m : ℕ}

/-- The first `finrank ℝ H` iterates span the whole forward orbit, including in dimension zero.
This dimension argument uses the first linear dependence to produce an invariant span. -/
private theorem cyclic_mem_span_finrank (A : H →L[ℝ] H) (u : H) (k : ℕ) :
    (A^k) u ∈ Submodule.span ℝ (Set.range fun i : Fin (Module.finrank ℝ H) => (A^i.val) u) := by
  classical
  let d := Module.finrank ℝ H
  let x (i : ℕ) := (A^i) u
  let K (n : ℕ) := Submodule.span ℝ (Set.range fun i : Fin n => x i.val)
  have step (n : ℕ) : A (x n) = x (n+1) := by simp [x,pow_succ',mul_apply_eq_comp]
  have generator (n j : ℕ) (hj : j < n) : x j ∈ K n :=
    Submodule.subset_span ⟨(⟨j,hj⟩ : Fin n),rfl⟩
  have recurrence : ∃ n ≤ d, x n ∈ K n := by
    by_contra! h
    have independent (n : ℕ) (hn : n ≤ d+1) : LinearIndependent ℝ (fun i : Fin n => x i.val) := by
      induction n with
      | zero => exact linearIndependent_empty_type
      | succ n ih =>
        have hh := (ih (by omega)).finSnoc (h n (by omega))
        convert hh using 1
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    have bound := (independent (d+1) le_rfl).fintype_card_le_finrank
    simp only [Fintype.card_fin] at bound
    change d+1 ≤ d at bound
    omega
  obtain ⟨n, hn, hrec⟩ := recurrence
  have invariant : K n ≤ (K n).comap A.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change A (x i.val) ∈ K n
    rw [step]
    by_cases h : i.val+1 = n
    · simpa [h] using hrec
    · exact generator n _ (by omega)
  have all_mem (i : ℕ) : x i ∈ K n := by
    induction i with
    | zero =>
      by_cases h : n = 0
      · simpa [h] using hrec
      · exact generator n 0 (by omega)
    | succ i ih =>
      rw [← step]
      exact invariant ih
  have incl : K n ≤ K d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact generator d _ (by omega)
  exact incl (all_mem k)

/-- A finite lossless prefix forces a real unit orbit with stationary correlations and the
prescribed first `m` lags. The prefix has the length from `lossless_prefix_data` with
`p = finrank ℝ H + 1`. The first Gram window also rules out `finrank ℝ H ≤ m`. -/
theorem orbitMoments_of_lossless_prefix (C : Ando A) (hw : 0 < w) (hw1 : w < 1)
    {v : ℕ → ℕ → H} {e : ℕ → H} (hr : ∀ n, WindowRules A w m (v n))
    (ht : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (e j)))
    (hen : ∀ j, j ≤ m+(Module.finrank ℝ H+1)+1 → C.energy (e j) = 1) :
    OrbitMoments A w m := by
  let d := Module.finrank ℝ H
  have h := lossless_prefix_data C hw hw1 (d+1) hr ht hen
  have hi : LinearIndependent ℝ (fun i : Fin (m+1) => e (0+i.val+1)) :=
    gram_independent w hw hw1 (fun i => e (0+i+1)) (m+1)
      (fun i j hji hi => h.2.1 0 (by omega) i j hji (by omega))
  have hm : m+1 ≤ d := by simpa [d] using hi.fintype_card_le_finrank
  let x (i : ℕ) := e (i+m+1)
  have fixed (i : ℕ) (hi : i ≤ d) : C.S (x i) = x i := (h.1 i (by omega)).2
  have step (i : ℕ) (hi : i < d) : A (x i) = x (i+1) := by
    show A (e (i+m+1)) = e ((i+1)+m+1)
    rw [show i+m+1 = (i+1)+m by omega]
    exact (h.1 (i+1) (by omega)).1
  have pstep (i : ℕ) : A ((A^i) (x 0)) = (A^(i+1)) (x 0) := by
    simp [pow_succ',mul_apply_eq_comp]
  have iter (i : ℕ) (hi : i ≤ d) : (A^i) (x 0) = x i := by
    induction i with
    | zero => simp
    | succ i ih => rw [← pstep, ih (by omega), step i (by omega)]
  have gen (i : Fin d) (z : H) :
      ⟪A ((A^i.val) (x 0)), A z⟫ = ⟪(A^i.val) (x 0), z⟫ := by
    rw [iter _ (by omega),step _ i.isLt]
    have adj := h.2.2.1 (i.val+m+1) (by omega) z
    rw [show i.val+m+1+1 = (i.val+1)+m+1 by omega] at adj
    change ⟪x (i.val+1),A z⟫ = 2*⟪x i.val,z⟫ - ⟪x i.val,C.S z⟫ at adj
    have comm : ⟪z,x i.val⟫ = ⟪x i.val,z⟫ := real_inner_comm _ _
    rw [C.symm (x i.val) z, fixed _ (by omega),comm] at adj
    linarith only [adj]
  have preserve (n : ℕ) (z : H) :
      ⟪A ((A^n) (x 0)), A z⟫ = ⟪(A^n) (x 0), z⟫ := by
    refine Submodule.span_induction (p := fun y _ => ⟪A y,A z⟫ = ⟪y,z⟫)
      ?_ ?_ ?_ ?_ (cyclic_mem_span_finrank A (x 0) n)
    · rintro _ ⟨i,rfl⟩
      exact gen i z
    · simp
    · intro a b _ _ ha hb
      simp only [map_add,inner_add_left,ha,hb]
    · intro r a _ ha
      simp only [map_smul,real_inner_smul_left,ha]
  refine ⟨x 0, ?_, ?_, ?_⟩
  · have hu := h.2.2.2 m (by omega)
    rw [real_inner_self_eq_norm_sq] at hu
    change ‖e (0+m+1)‖ = 1
    rw [Nat.zero_add]
    nlinarith [norm_nonneg (e (m+1))]
  · intro n j
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n+1+j = (n+j)+1 by omega, ← pstep n, ← pstep (n+j)]
      exact (preserve n ((A^(n+j)) (x 0))).trans ih
  · intro j _ hj
    rw [iter j (by omega),real_inner_comm]
    simpa [x,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      h.2.1 m (by omega) j 0 (by omega) hj

#print axioms orbitMoments_of_lossless_prefix

end
end Anderson.General
