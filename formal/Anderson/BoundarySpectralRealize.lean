import Anderson.BoundaryRealizeModes

namespace Anderson.General
noncomputable section
open Complex Finset BoundaryRealize
open scoped ComplexConjugate
variable {d : ℕ}

/-- Two unit phases with the same cosine are equal or conjugate. -/
private theorem cos_power_eq {z u : ℂ} (hz : ‖z‖ = 1) (hu : ‖u‖ = 1)
    (hr : z.re = u.re) (j : ℕ) : (z^j).re = (u^j).re := by
  have hs : z.im^2 = u.im^2 := by
    rw [← Complex.sq_norm_sub_sq_re, ← Complex.sq_norm_sub_sq_re, hz, hu, hr]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · rw [Complex.ext hr h]
  · have heq : z = conj u := Complex.ext (by simpa using hr) (by simpa using h)
    rw [heq, ← map_pow, Complex.conj_re]

/-- A probability law on peripheral phases realizing the cosine moments gives a
single unit vector in the original real space. Conjugate phases share a real
rotation plane, so their masses are pooled exactly once. -/
theorem orbitMoments_of_phaseMoments (M : Matrix (Fin d) (Fin d) ℝ)
    (hw : 0 < matrixW M) {m : ℕ}
    (h : PhaseMoments (normComplex M) (matrixW M) m) :
    OrbitMoments ((matrixW M)⁻¹ • realOp M) (matrixW M) m := by
  classical
  obtain ⟨s, p, hper, hp, hmass, hmom⟩ := h
  let U := s.image Complex.re
  have rep (c : ℝ) : ∃ z : ℂ, c ∈ U → z ∈ s ∧ z.re = c := by
    by_cases hc : c ∈ U
    · obtain ⟨z, hz, hzc⟩ := Finset.mem_image.mp hc
      exact ⟨z, fun _ => ⟨hz, hzc⟩⟩
    · exact ⟨0, fun h => (hc h).elim⟩
  choose Z hZ using rep
  have vec (c : ℝ) : ∃ x : CV d, c ∈ U →
      ‖reVec x‖ = 1 ∧ normComplex M x = Z c • x := by
    by_cases hc : c ∈ U
    · obtain ⟨x, hx⟩ := normalized_phase_vector (hper _ (hZ c hc).1).2
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => (hc h).elim⟩
  choose X hX using vec
  let a (c : ℝ) := ∑ z ∈ s with z.re = c, p z
  have ha (c : ℝ) : 0 ≤ a c :=
    Finset.sum_nonneg fun z hz => hp z (Finset.mem_filter.mp hz).1
  have hproj (z : ℂ) (hz : z ∈ s) : z.re ∈ U := Finset.mem_image_of_mem _ hz
  have weights (j : ℕ) : ∑ c ∈ U, a c * ((Z c)^j).re = ∑ z ∈ s, p z * (z^j).re := by
    rw [← Finset.sum_fiberwise_of_maps_to hproj (fun z : ℂ => p z * (z^j).re)]
    apply Finset.sum_congr rfl
    intro c hc
    dsimp [a]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨hzs, hzc⟩ := Finset.mem_filter.mp hz
    rw [cos_power_eq (hper _ (hZ c hc).1).1 (hper z hzs).1 ((hZ c hc).2.trans hzc.symm)]
  let v : RV d := ∑ c ∈ U, Real.sqrt (a c) • reVec (X c)
  let A := (matrixW M)⁻¹ • realOp M
  have gram (n j : ℕ) : inner ℝ ((A^n) v) ((A^(n+j)) v) =
      ∑ c ∈ U, a c * ((Z c)^j).re := by
    simp only [v, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.sum_eq_single_of_mem c hc]
    · rw [show inner ℝ ((A^n) (reVec (X c))) ((A^(n+j)) (reVec (X c))) = ((Z c)^j).re from
          same_phase M hw (hper _ (hZ c hc).1).1 (hX c hc).2 (hX c hc).1 n j,
        ← mul_assoc, Real.mul_self_sqrt (ha c)]
    · intro b hb hbc
      have hd : (Z c).re ≠ (Z b).re := by rw [(hZ c hc).2, (hZ b hb).2]; exact hbc.symm
      have hz := diff_phases M hw (hper _ (hZ b hb).1).1 hd.symm (hX b hb).2 (hX c hc).2 n (n+j)
      simp [A, hz]
  have gram' (n j : ℕ) : inner ℝ ((A^n) v) ((A^(n+j)) v) = ∑ z ∈ s, p z * (z^j).re :=
    (gram n j).trans (weights j)
  refine ⟨v, ?_, ?_, ?_⟩
  · have h := gram' 0 0
    simp only [zero_add, pow_zero, one_apply_eq_self, real_inner_self_eq_norm_sq,
      Complex.one_re, mul_one, hmass] at h
    nlinarith [norm_nonneg v]
  · intro n j
    exact (gram' n j).trans (by simpa using (gram' 0 j).symm)
  · intro j hj hjm
    simpa using (gram' 0 j).trans (hmom j hj hjm)

#print axioms orbitMoments_of_phaseMoments
end
end Anderson.General
