import Anderson.BoundaryFinite
import Anderson.BoundarySpectralExtract
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Topology
open scoped RealInnerProductSpace
namespace Anderson.General
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {A : H →L[ℝ] H} {w : ℝ} {m : ℕ}

private theorem boundary_unit_at_dimension (C : Ando A) (hw : 0 < w) (hw1 : w < 1)
    (hno : ¬ OrbitMoments A w m) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ u : ℕ → H, WindowRules A w m u → C.energy (u 0) = 1 → C.energy (u (m+Module.finrank ℝ H+3)) ≤ η := by
  let p := Module.finrank ℝ H + 1
  classical
  by_contra! h
  let t (n : ℕ) := 1-(1/2 : ℝ)^(n+1)
  have ht₁ n : 0 < t n := by
    have hh := pow_lt_one₀ (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ)<1)
      (by omega : n+1 ≠ 0)
    exact sub_pos.mpr hh
  have ht₂ n : t n < 1 := by dsimp [t]; have := pow_pos (by norm_num : (0:ℝ)<1/2) (n+1); linarith
  have ht : Tendsto t atTop (𝓝 1) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)
    have hh' : Tendsto (fun n : ℕ => (1/2:ℝ)^n * (1/2:ℝ)) atTop (𝓝 (0*(1/2:ℝ))) :=
      hh.mul_const (1/2:ℝ)
    have hh'' := (tendsto_const_nhds (x := (1:ℝ))).sub hh'
    simpa only [t,pow_succ,zero_mul,sub_zero] using hh''
  choose u hu hu₀ hub using fun n : ℕ => h (t n) (ht₁ n) (ht₂ n)
  let v (n j : ℕ) := u n (j+1)
  have hv (n : ℕ) : WindowRules A w m (v n) := by
    simpa [v,Nat.add_comm] using (hu n).rescale_shift 1 (1:ℝ)
  have energy_le (n j : ℕ) : C.energy (u n j) ≤ 1 := by
    calc _ ≤ C.energy (u n 0) := (hu n).antitone C (Nat.zero_le j)
         _ = 1 := hu₀ n
  have hball (n j : ℕ) : v n j ∈ Metric.closedBall (0:H) 2 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have hsq := C.image_sq (u n j)
    have hle := energy_le n j
    have hstep := (hu n).norm_step j
    change ‖u n (j+1)‖ ≤ 2
    nlinarith only [hsq,hle,hstep,sq_nonneg (‖A (u n j)‖-2)]
  let _ := FiniteDimensional.proper ℝ H
  have hc := isCompact_pi_infinite (ι := ℕ) (fun _ => isCompact_closedBall (0:H) 2)
  obtain ⟨e,_,φ,hφ,he⟩ := hc.tendsto_subseq (x := v) hball
  have hcoord (j : ℕ) : Tendsto (fun n => v (φ n) j) atTop (𝓝 (e j)) :=
    tendsto_pi_nhds.mp he j
  have hlim (j : ℕ) (hj : j ≤ m+p+1) : Tendsto (fun n => C.energy (v n j)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    · exact Eventually.of_forall (fun n =>
        (hub n).le.trans ((hu n).antitone C (by dsimp [p] at hj; omega : j+1 ≤ m+Module.finrank ℝ H+3)))
    · exact Eventually.of_forall (fun n => energy_le n (j+1))
  apply hno
  apply orbitMoments_of_lossless_prefix C hw hw1 (fun n => hv (φ n)) hcoord
  intro j hj
  exact tendsto_nhds_unique (C.energy_cont.continuousAt.tendsto.comp (hcoord j))
    ((hlim j hj).comp hφ.tendsto_atTop)

/-- A common strict contraction of the scaled energy, from every tail of
every valid run. The relative normalization also covers a singular energy. -/
theorem boundary_block_at_dimension (C : Ando A) (hw : 0 < w) (hw1 : w < 1)
    (hno : ¬ OrbitMoments A w m) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ u : ℕ → H,
      WindowRules A w m u → ∀ k, C.energy (u (k+(m+Module.finrank ℝ H+3))) ≤ η*C.energy (u k) := by
  let N := m+Module.finrank ℝ H+3
  obtain ⟨η,hη,hη',hb⟩ := boundary_unit_at_dimension C hw hw1 hno
  refine ⟨η,hη,hη',?_⟩
  intro u hu k
  by_cases hz : C.energy (u k) = 0
  · simpa [hz] using (hu.antitone C (by omega : k ≤ k+N))
  have hpos := lt_of_le_of_ne (C.energy_nonneg (u k)) (Ne.symm hz)
  let c := (Real.sqrt (C.energy (u k)))⁻¹
  have hc : c^2 = (C.energy (u k))⁻¹ := by
    dsimp [c]; rw [inv_pow,Real.sq_sqrt hpos.le]
  have hstart : C.energy (c • u (k+0)) = 1 := by
    rw [Nat.add_zero,C.energy_smul,hc,inv_mul_cancel₀ hz]
  have hh := hb _ (hu.rescale_shift k c) hstart
  rw [C.energy_smul,hc,← div_eq_inv_mul] at hh
  exact (div_le_iff₀ hpos).mp hh

/-- For the matrix problem the finite energy block length is exactly m+d+3. -/
theorem matrix_boundary_energy_block {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hw : 0 < matrixW M) (hw1 : matrixW M < 1) (m : ℕ)
    (hno : ¬ PhaseMoments (normComplex M) (matrixW M) m) :
    ∃ C : Ando ((matrixW M)⁻¹ • realOp M), ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ u : ℕ → RV d, WindowRules ((matrixW M)⁻¹ • realOp M) (matrixW M) m u →
      ∀ k, C.energy (u (k+(m+d+3))) ≤ η*C.energy (u k) := by
  obtain ⟨C⟩ := ando_at_matrixW M hw
  refine ⟨C, ?_⟩
  simpa using boundary_block_at_dimension C hw hw1 (fun ho => hno (phaseMoments_of_orbitMoments M ho))

#print axioms boundary_block_at_dimension
#print axioms matrix_boundary_energy_block
end
end Anderson.General
