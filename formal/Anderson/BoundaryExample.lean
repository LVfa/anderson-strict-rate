import Anderson.BoundaryDefs
import Anderson.BoundaryExampleCore

/-! A concrete separation of contact-angle moments and moments supported on
actual peripheral eigenvalues. -/
namespace Anderson.General
noncomputable section

private theorem normalized_coords (x : CV 3) (i : Fin 3) :
    normComplex boundaryExampleMatrix x i = ![x 0, -x 1/2 - x 2, -x 2/2] i := by
  change (((matrixW boundaryExampleMatrix)⁻¹ : ℝ) : ℂ) *
    complexOp boundaryExampleMatrix x i = _
  rw [boundaryExample_matrixW,boundaryExample_coords]
  fin_cases i <;> norm_num <;> ring

/-- Exactly +1 is an actual peripheral eigenvalue of the normalized operator. -/
theorem boundaryExample_peripheral_iff (z : ℂ) :
    (‖z‖=1 ∧ ∃ x : CV 3, x ≠ 0 ∧ normComplex boundaryExampleMatrix x = z • x) ↔
    z = 1 := by
  constructor
  · rintro ⟨hz, x, hx, hAx⟩
    have he (i : Fin 3) : ![x 0, -x 1/2 - x 2, -x 2/2] i = z*x i := by
      rw [← normalized_coords]
      exact congrArg (fun v : CV 3 => v i) hAx
    have h₂ : -x 2/2 = z*x 2 := he 2
    have h₁ : -x 1/2 - x 2 = z*x 1 := he 1
    have h₀ : x 0 = z*x 0 := he 0
    have hzhalf : z + 1/2 ≠ 0 := by
      intro h
      have hz' : z=-1/2 := by linear_combination h
      rw [hz'] at hz
      norm_num at hz
    have hx₂ : x 2=0 := (mul_eq_zero.mp
      (show (z+1/2)*x 2=0 by linear_combination -h₂)).resolve_left hzhalf
    rw [hx₂,sub_zero] at h₁
    have hx₁ : x 1=0 := (mul_eq_zero.mp
      (show (z+1/2)*x 1=0 by linear_combination -h₁)).resolve_left hzhalf
    by_contra hz'
    have hx₀ : x 0=0 := (mul_eq_zero.mp
      (show (z-1)*x 0=0 by linear_combination -h₀)).resolve_left (sub_ne_zero.mpr hz')
    apply hx
    ext i : 1
    fin_cases i
    · exact hx₀
    · exact hx₁
    · exact hx₂
  · rintro rfl
    let e : CV 3 := WithLp.toLp 2 ![(1:ℂ),0,0]
    refine ⟨by norm_num, e, ?_, ?_⟩
    · intro he
      have h := congrArg (fun v : CV 3 => v 0) he
      norm_num [e] at h
    · ext i : 1
      rw [normalized_coords]
      fin_cases i <;> norm_num [e]

/-- The contact phases +1 and -1 carry weights 3/4 and 1/4 which realize
the memory-one cosine moment at w = 1/2. -/
theorem boundaryExample_contact_moments :
    ∃ (s : Finset ℂ) (p : ℂ → ℝ),
      (∀ z ∈ s, ‖z‖=1 ∧ boundaryExampleContact ((matrixW boundaryExampleMatrix : ℂ) * z)) ∧
      (∀ z ∈ s, 0 ≤ p z) ∧ (∑ z ∈ s, p z)=1 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 1 → ∑ z ∈ s, p z*(z^j).re=(matrixW boundaryExampleMatrix)^j := by
  classical
  refine ⟨{1,-1}, fun z => if z=1 then 3/4 else 1/4, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      convert boundaryExample_contacts.1 using 1
      norm_num [boundaryExample_matrixW]
    · refine ⟨by norm_num, ?_⟩
      convert boundaryExample_contacts.2 using 1
      norm_num [boundaryExample_matrixW]
  · intro z _
    change 0 ≤ (if z=1 then 3/4 else 1/4 : ℝ)
    split <;> norm_num
  · norm_num
  · intro j hj hj'
    obtain rfl : j=1 := by omega
    norm_num [boundaryExample_matrixW]

/-- The same moment cannot be achieved by actual unit-modulus eigenvalues. -/
theorem boundaryExample_no_phase_moments :
    ¬ PhaseMoments (normComplex boundaryExampleMatrix) (matrixW boundaryExampleMatrix) 1 := by
  rintro ⟨s,p,hphase,_,hsum,hm⟩
  have h₁ := hm 1 (by decide) (by decide)
  have hsame : (∑ z ∈ s, p z * (z^1).re) = ∑ z ∈ s, p z := by
    apply Finset.sum_congr rfl
    intro z hz
    have hz₁ := (boundaryExample_peripheral_iff z).mp (hphase z hz)
    simp [hz₁]
  rw [hsame,hsum,boundaryExample_matrixW] at h₁
  norm_num at h₁

#print axioms boundaryExample_peripheral_iff
#print axioms boundaryExample_contact_moments
#print axioms boundaryExample_no_phase_moments

end
end Anderson.General

