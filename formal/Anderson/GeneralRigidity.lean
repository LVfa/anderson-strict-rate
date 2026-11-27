import Anderson.GeneralEnergy

open Filter Topology
open scoped RealInnerProductSpace
namespace Anderson.General
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A : H →L[ℝ] H} {w : ℝ} {m : ℕ}

/-- Consequences of the ordinary minimum-norm affine window, in normalized mixed
coordinates. The coefficients themselves are not part of this relation. -/
structure WindowRules (A : H →L[ℝ] H) (w : ℝ) (m : ℕ) (u : ℕ → H) : Prop where
  orth : ∀ i j : ℕ, j ≤ i → i-j ≤ m →
    ⟪u (i+1), A (u j)⟫ = w^(i-j) * ⟪u (i+1),u (i+1)⟫
  span : ∀ b : ℕ, u (b+m+1) ∈ Submodule.span ℝ
    (Set.range fun j : Fin (m+1) => A (u (b+j.val)))

variable {u : ℕ → H}
theorem WindowRules.diagonal (h : WindowRules A w m u) (i : ℕ) :
    ⟪u (i+1),A (u i)⟫ = ⟪u (i+1),u (i+1)⟫ := by simpa using h.orth i i le_rfl (by omega)

theorem WindowRules.antitone (h : WindowRules A w m u) (C : Ando A) :
    Antitone (fun i => C.energy (u i)) :=
  antitone_nat_of_succ_le (fun i => C.decrease (h.diagonal i))

theorem WindowRules.norm_step (h : WindowRules A w m u) (i : ℕ) : ‖u (i+1)‖ ≤ ‖A (u i)‖ := by
  have hh := real_inner_le_norm (u (i+1)) (A (u i))
  rw [h.diagonal i,real_inner_self_eq_norm_sq] at hh
  by_cases hz : ‖u (i+1)‖ = 0
  · rw [hz]; exact norm_nonneg _
  · exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp
      (by simpa [sq] using hh)

theorem WindowRules.rescale_shift (h : WindowRules A w m u) (k : ℕ) (c : ℝ) :
    WindowRules A w m (fun i => c • u (k+i)) := by
  constructor
  · intro i j hj hd
    have hh := h.orth (k+i) (k+j) (by omega) (by omega)
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    rw [← Nat.add_assoc,hh, show k+i-(k+j)=i-j by omega]
    ring
  · intro b
    let f : H →ₗ[ℝ] H := c • LinearMap.id
    have hh := Submodule.apply_mem_span_image_of_mem_span f (h.span (k+b))
    rw [← Set.range_comp] at hh
    simpa [f, Function.comp_def, Nat.add_assoc] using hh

/-- Rigidity of an energy-one limit of whole windows. Only the columns of the
limiting windows are proved independent; the approximants may have any rank. -/
theorem no_lossless_prefix (C : Ando A) (hw : 0 < w) (hw1 : w < 1) (hm : 1 ≤ m)
    (p : ℕ) (hp : ‖A^p‖ < 1)
    {v : ℕ → ℕ → H} {e : ℕ → H} (hr : ∀ n, WindowRules A w m (v n))
    (ht : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (e j)))
    (hen : ∀ j, j ≤ m+p+1 → C.energy (e j) = 1) : False := by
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
  have fixstep (b : ℕ) (hb : b < p) : A (e (b+m)) = e (b+m+1) := by
    let f (j : ℕ) := e (b+j+1)
    have band (i j : ℕ) (hj : j ≤ i) (hi : i ≤ m) :
        ⟪f i,C.S (f j)⟫ = w^(i-j) ∧ ⟪f i,f j⟫ = w^(i-j) := by
      have hs := orth (b+i) (b+j) (by omega) (by omega)
      rw [(ker (b+j) (by omega)).1,unit _ (by omega), mul_one,show b+i-(b+j)=i-j by omega] at hs
      have ha := orth (b+i+1) (b+j+1) (by omega) (by omega)
      rw [(ker (b+i+1) (by omega)).2,unit _ (by omega),mul_one,show b+i+1-(b+j+1)=i-j by omega] at ha
      exact ⟨hs,by dsimp [f]; linarith only [ha,hs]⟩
    let g (j : Fin (m+1)) := f j.val
    have hi : LinearIndependent ℝ g := gram_independent w hw hw1 f (m+1)
      (fun i j hj hlt => (band i j hj (by omega)).2)
    have comp (i j : Fin (m+1)) : ⟪g i,C.S (g j)⟫ = ⟪g i,g j⟫ := by
      by_cases h : j.val ≤ i.val
      · exact (band _ _ h (by omega)).1.trans (band _ _ h (by omega)).2.symm
      · rw [C.symm,real_inner_comm (g j) (g i)]
        exact (band _ _ (by omega : i.val ≤ j.val) (by omega)).1.trans
          (band _ _ (by omega : i.val ≤ j.val) (by omega)).2.symm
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
    exact (ker (b+m) (by omega)).1.trans (compression_intersection_fixed C.S.toLinearMap g comp he hy hyx)
  have iter (i : ℕ) (hip : i ≤ p) : e (i+m) = (A^i) (e m) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show i+1+m=i+m+1 by omega,← fixstep _ (by omega),ih (by omega),pow_succ']
      rfl
  have norm_one (i : ℕ) (hh : 0 < i) (hi : i ≤ m+p+1) : ‖e i‖ = 1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hh := unit j (by omega)
    rw [real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (e (j+1))]
  have h := (A^p).le_opNorm (e m)
  rw [← iter p le_rfl,norm_one _ (by omega) (by omega),norm_one _ (by omega) (by omega),mul_one] at h
  exact (not_lt.mpr h) hp

theorem no_lossless_limit (C : Ando A) (hw : 0 < w) (hw1 : w < 1) (hm : 1 ≤ m)
    (hp : ∃ p : ℕ, ‖A^p‖ < 1)
    {v : ℕ → ℕ → H} {e : ℕ → H} (hr : ∀ n, WindowRules A w m (v n))
    (ht : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (e j)))
    (hen : ∀ j, C.energy (e j) = 1) : False := by
  obtain ⟨p,hp⟩ := hp
  exact no_lossless_prefix C hw hw1 hm p hp hr ht (fun j _ => hen j)

#print axioms no_lossless_prefix
#print axioms no_lossless_limit
end
end Anderson.General
