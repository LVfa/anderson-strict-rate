import Anderson.BoundaryDefs

open Filter Topology
open scoped RealInnerProductSpace
namespace Anderson.General
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A : H →L[ℝ] H} {w : ℝ} {m : ℕ}

/-- Data on a finite energy-one limit. The consecutive exact steps, fixed
vectors, and Gram entries are obtained before any spectral argument. -/
theorem lossless_prefix_data (C : Ando A) (hw : 0 < w) (hw1 : w < 1) (p : ℕ)
    {v : ℕ → ℕ → H} {e : ℕ → H} (hr : ∀ n, WindowRules A w m (v n))
    (ht : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (e j)))
    (hen : ∀ j, j ≤ m+p+1 → C.energy (e j) = 1) :
    (∀ b, b < p → A (e (b+m)) = e (b+m+1) ∧ C.S (e (b+m+1)) = e (b+m+1)) ∧
    (∀ b, b < p → ∀ i j : ℕ, j ≤ i → i ≤ m →
      ⟪e (b+i+1),e (b+j+1)⟫ = w^(i-j)) ∧
    (∀ n, n ≤ m+p → ∀ z, ⟪e (n+1),A z⟫ = 2*⟪e n,z⟫ - ⟪e n,C.S z⟫) ∧
    (∀ n, n ≤ m+p → ⟪e (n+1),e (n+1)⟫ = 1) := by
  have orth (i j : ℕ) (hj : j ≤ i) (hd : i-j ≤ m) :
      ⟪e (i+1), A (e j)⟫ = w^(i-j) * ⟪e (i+1),e (i+1)⟫ := by
    have h₁ := (ht (i+1)).inner (𝕜 := ℝ) (A.continuous.continuousAt.tendsto.comp (ht j))
    have h₂ := ((ht (i+1)).inner (𝕜 := ℝ) (ht (i+1))).const_mul (w^(i-j))
    exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun n => ((hr n).orth i j hj hd).symm))
  have diag (j : ℕ) : ⟪e (j+1),A (e j)⟫ = ⟪e (j+1),e (j+1)⟫ := by
    simpa using orth j j le_rfl (by omega)
  have ker (j : ℕ) (hj : j ≤ m+p) := C.kernel (diag j)
    ((hen j (by omega)).trans (hen (j+1) (by omega)).symm)
  have unit (j : ℕ) (hj : j ≤ m+p) : ⟪e (j+1),e (j+1)⟫ = 1 := by
    have hh := hen (j+1) (by omega)
    unfold Ando.energy at hh
    rw [← (ker j hj).1,diag j] at hh
    linarith
  have band (b : ℕ) (hb : b < p) (i j : ℕ) (hj : j ≤ i) (hi : i ≤ m) :
        ⟪e (b+i+1),C.S (e (b+j+1))⟫ = w^(i-j) ∧ ⟪e (b+i+1),e (b+j+1)⟫ = w^(i-j) := by
      have hs := orth (b+i) (b+j) (by omega) (by omega)
      rw [(ker (b+j) (by omega)).1,unit _ (by omega), mul_one,show b+i-(b+j)=i-j by omega] at hs
      have ha := orth (b+i+1) (b+j+1) (by omega) (by omega)
      rw [(ker (b+i+1) (by omega)).2,unit _ (by omega),mul_one,show b+i+1-(b+j+1)=i-j by omega] at ha
      exact ⟨hs,by linarith only [ha,hs]⟩
  have fixstep (b : ℕ) (hb : b < p) :
      A (e (b+m)) = e (b+m+1) ∧ C.S (e (b+m+1)) = e (b+m+1) := by
    let f (j : ℕ) := e (b+j+1)
    let g (j : Fin (m+1)) := f j.val
    have hi : LinearIndependent ℝ g := gram_independent w hw hw1 f (m+1)
      (fun i j hj hlt => (band b hb i j hj (by omega)).2)
    have comp (i j : Fin (m+1)) : ⟪g i,C.S (g j)⟫ = ⟪g i,g j⟫ := by
      by_cases h : j.val ≤ i.val
      · exact (band b hb _ _ h (by omega)).1.trans (band b hb _ _ h (by omega)).2.symm
      · rw [C.symm,real_inner_comm (g j) (g i)]
        exact (band b hb _ _ (by omega : i.val ≤ j.val) (by omega)).1.trans
          (band b hb _ _ (by omega : i.val ≤ j.val) (by omega)).2.symm
    have hd : Disjoint (Submodule.span ℝ (Set.range g)) C.S.toLinearMap.ker := by
      apply Submodule.disjoint_def.mpr
      intro x hx hk
      have hh := compression_pair C.S.toLinearMap g comp hx hx
      change C.S x = 0 at hk
      change ⟪x,C.S x⟫ = ⟪x,x⟫ at hh
      rw [hk,inner_zero_right] at hh
      exact inner_self_eq_zero.mp hh.symm
    have heq : (fun j : Fin (m+1) => A (e (b+j.val))) = C.S.toLinearMap ∘ g := by
      funext j; exact (ker (b+j.val) (by omega)).1
    have hli : LinearIndependent ℝ (fun j : Fin (m+1) => A (e (b+j.val))) := by
      rw [heq]; exact (C.S.toLinearMap.linearIndependent_iff_of_disjoint hd).mpr hi
    have hx := mem_span_of_tendsto_window
      (fun j : Fin (m+1) => A.continuous.continuousAt.tendsto.comp (ht (b+j.val)))
      (ht (b+m+1)) hli (Eventually.of_forall fun n => (hr n).span b)
    rw [heq,Set.range_comp,← Submodule.map_span] at hx
    obtain ⟨y,hy,hyx⟩ := Submodule.mem_map.mp hx
    have he : e (b+m+1) ∈ Submodule.span ℝ (Set.range g) :=
      Submodule.subset_span ⟨Fin.last m,rfl⟩
    have fixS := compression_intersection_fixed C.S.toLinearMap g comp he hy hyx
    exact ⟨(ker (b+m) (by omega)).1.trans fixS, fixS⟩
  exact ⟨fixstep, fun b hb i j hj hi => (band b hb i j hj hi).2, fun n hn => (ker n hn).2, unit⟩

/-- In an infinite lossless limit the orbit beginning at e_(m+1) has
stationary correlations at every lag. -/
theorem orbitMoments_of_lossless (C : Ando A) (hw : 0 < w) (hw1 : w < 1)
    {v : ℕ → ℕ → H} {e : ℕ → H} (hr : ∀ n, WindowRules A w m (v n))
    (ht : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (e j)))
    (hen : ∀ j, C.energy (e j) = 1) : OrbitMoments A w m := by
  have data (p : ℕ) := lossless_prefix_data C hw hw1 p hr ht (fun j _ => hen j)
  let x (i : ℕ) := e (i+m+1)
  have fixed (i : ℕ) : C.S (x i) = x i := ((data (i+1)).1 i (by omega)).2
  have step (i : ℕ) : A (x i) = x (i+1) := by
    show A (e (i+m+1)) = e ((i+1)+m+1)
    rw [show i+m+1 = (i+1)+m by omega]
    exact ((data (i+2)).1 (i+1) (by omega)).1
  have shift (i j : ℕ) : ⟪x (i+1),x (j+1)⟫ = ⟪x i,x j⟫ := by
    have h := (data (i+2)).2.2.1 (i+m+1) (by omega) (x j)
    rw [show i+m+1+1 = (i+1)+m+1 by omega] at h
    change ⟪x (i+1), A (x j)⟫ = 2*⟪x i,x j⟫ - ⟪x i,C.S (x j)⟫ at h
    rw [step, fixed] at h
    linarith
  have iter (i : ℕ) : (A^i) (x 0) = x i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',mul_apply_eq_comp]; exact (congrArg A ih).trans (step i)
  refine ⟨x 0, ?_, ?_, ?_⟩
  · have h := (data 1).2.2.2 m (by omega)
    rw [real_inner_self_eq_norm_sq] at h
    change ‖e (0+m+1)‖ = 1
    rw [Nat.zero_add]
    nlinarith [norm_nonneg (e (m+1))]
  · intro n j
    simp only [iter]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n+1+j = (n+j)+1 by omega, shift, ih]
  · intro j _ hj
    rw [iter,real_inner_comm]
    simpa [x,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      ((data (m+1)).2.1 m (by omega) j 0 (by omega) hj)

#print axioms lossless_prefix_data
#print axioms orbitMoments_of_lossless
end
end Anderson.General
