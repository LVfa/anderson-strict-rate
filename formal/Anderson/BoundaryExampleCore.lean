import Anderson.General

/-! The real three-dimensional matrix that separates numerical contact phases
from phases of actual peripheral eigenvalues. -/
namespace Anderson.General
noncomputable section
open scoped ComplexConjugate

/-- A scalar one-half and a negative two-dimensional Jordan block. -/
def boundaryExampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/2, 0, 0; 0, -1/4, -1/2; 0, 0, -1/4]

theorem boundaryExample_coords (x : CV 3) (i : Fin 3) :
    complexOp boundaryExampleMatrix x i =
      ![x 0/2, -x 1/4 - x 2/2, -x 2/4] i := by
  change (∑ j, (boundaryExampleMatrix i j : ℂ) * x j) = _
  fin_cases i <;> norm_num [boundaryExampleMatrix, Fin.sum_univ_succ] <;> ring_nf <;> rfl

private theorem norm_sq_coords (x : CV 3) :
    ‖x‖^2 = ‖x 0‖^2 + ‖x 1‖^2 + ‖x 2‖^2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_succ, add_assoc]

private theorem form_coords (x : CV 3) :
    inner ℂ x (complexOp boundaryExampleMatrix x) =
      (x 0 * conj (x 0))/2 - (x 1 * conj (x 1))/4 -
      (x 2 * conj (x 1))/2 - (x 2 * conj (x 2))/4 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, boundaryExample_coords, Fin.sum_univ_succ]
  simp
  ring

/-- Global bound over the full complex Euclidean space. -/
theorem boundaryExample_form_bound (x : CV 3) :
    ‖inner ℂ x (complexOp boundaryExampleMatrix x)‖ ≤ (1/2:ℝ) * ‖x‖^2 := by
  rw [form_coords, norm_sq_coords]
  calc
    _ ≤ ‖(x 0 * conj (x 0))/2‖ + ‖(x 1 * conj (x 1))/4‖ +
        ‖(x 2 * conj (x 1))/2‖ + ‖(x 2 * conj (x 2))/4‖ := by
      grw [norm_sub_le, norm_sub_le, norm_sub_le]
    _ ≤ _ := by
      norm_num [norm_div, norm_mul]
      nlinarith only [sq_nonneg (‖x 1‖-‖x 2‖)]

private def posVector : CV 3 := WithLp.toLp 2 ![(1:ℂ), 0, 0]
private def negVector : CV 3 := WithLp.toLp 2 ![(0:ℂ), 1, 1]

private theorem posVector_norm : ‖posVector‖^2 = 1 := by
  norm_num [norm_sq_coords,posVector]
private theorem negVector_norm : ‖negVector‖^2 = 2 := by
  norm_num [norm_sq_coords,negVector]
private theorem posVector_form :
    inner ℂ posVector (complexOp boundaryExampleMatrix posVector) = 1/2 := by
  norm_num [form_coords,posVector]
private theorem negVector_form :
    inner ℂ negVector (complexOp boundaryExampleMatrix negVector) = -1 := by
  norm_num [form_coords,negVector]

/-- The complexified numerical radius is exactly one-half. -/
theorem boundaryExample_matrixW : matrixW boundaryExampleMatrix = 1/2 := by
  refine le_antisymm ?_ ?_
  · apply ciSup_le
    intro x
    by_cases hx : x=0
    · simp [hx]
    · exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) _)).mpr (boundaryExample_form_bound x)
  · have h := num_bound boundaryExampleMatrix posVector
    rw [posVector_form,posVector_norm] at h
    norm_num at h ⊢
    linarith

/-- A unit vector attaining the given complex numerical value. -/
def boundaryExampleContact (z : ℂ) : Prop :=
  ∃ x : CV 3, ‖x‖=1 ∧ inner ℂ x (complexOp boundaryExampleMatrix x)=z

private theorem contact_of_form {x : CV 3} (hx : 0 < ‖x‖) {z : ℂ}
    (h : inner ℂ x (complexOp boundaryExampleMatrix x) = z * ((‖x‖^2 : ℝ) : ℂ)) :
    boundaryExampleContact z := by
  refine ⟨((‖x‖⁻¹:ℝ):ℂ) • x, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx)]
    exact inv_mul_cancel₀ hx.ne'
  · rw [map_smul,inner_smul_left,inner_smul_right,h]
    rw [show (starRingEnd ℂ) ((‖x‖⁻¹ : ℝ) : ℂ) = ((‖x‖⁻¹ : ℝ) : ℂ) from Complex.conj_ofReal _]
    simp only [Complex.ofReal_inv,Complex.ofReal_pow]
    have hc : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    field_simp

/-- Both points of the real diameter are attained numerical boundary values. -/
theorem boundaryExample_contacts :
    boundaryExampleContact (1/2) ∧ boundaryExampleContact (-1/2) := by
  constructor
  · apply contact_of_form (x := posVector)
    · nlinarith [posVector_norm, norm_nonneg posVector]
    · norm_num [posVector_form,posVector_norm]
  · apply contact_of_form (x := negVector)
    · nlinarith [negVector_norm, norm_nonneg negVector]
    · norm_num [negVector_form,negVector_norm]


/-- All complex boundary contacts of this matrix are the two real endpoints. -/
theorem boundaryExample_all_contacts (z : ℂ) (hz : ‖z‖=1/2) :
    boundaryExampleContact z ↔ z=1/2 ∨ z=-1/2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x,hx,hform⟩
    let p := ‖x 0‖^2
    let n := ‖x 1‖^2 + ‖x 2‖^2
    let c := p/2 - n/4
    have hp : 0 ≤ p := sq_nonneg _
    have hn : 0 ≤ n := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hpn : p+n=1 := by
      have h := norm_sq_coords x
      rw [hx] at h
      dsimp [p,n]
      linarith
    -- The last two coordinates contribute a disk of radius n/4.
    have hcenter : z - (c:ℂ) = -(x 2 * conj (x 1))/2 := by
      rw [← hform,form_coords,Complex.mul_conj',Complex.mul_conj',Complex.mul_conj']
      dsimp [p,n,c]
      push_cast
      ring
    have hD : ‖z-(c:ℂ)‖ ≤ n/4 := by
      rw [hcenter]
      norm_num [norm_div, norm_mul, n]
      nlinarith only [sq_nonneg (‖x 1‖-‖x 2‖)]
    have ht : ‖z‖ ≤ n/4 + |c| := calc
      ‖z‖ = ‖(z-(c:ℂ))+(c:ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖z-(c:ℂ)‖ + ‖(c:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith only [hD]
    rw [hz] at ht
    by_cases hc : 0 ≤ c
    · rw [abs_of_nonneg hc] at ht
      dsimp only [c] at ht
      have h₀ : n=0 := by linarith
      have h₁ : p=1 := by linarith
      have hcz : z-(1/2:ℂ)=0 := by
        apply norm_le_zero_iff.mp
        simpa [c,h₀,h₁] using hD
      exact Or.inl (sub_eq_zero.mp hcz)
    · rw [abs_of_neg (lt_of_not_ge hc)] at ht
      dsimp only [c] at ht
      have h₀ : p=0 := by linarith
      have h₁ : n=1 := by linarith
      have hD' : ‖z-(-(1/4):ℂ)‖ ≤ 1/4 := by
        simpa [c,h₀,h₁] using hD
      have hs := Complex.sq_norm_sub_sq_re z
      rw [hz] at hs
      have ht' := Complex.sq_norm_sub_sq_re (z-(-(1/4):ℂ))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hD' 2
      have hproj : -z.re ≤ 1/2 := by simpa [hz] using (Complex.re_le_norm (-z))
      have hre : z.re = -1/2 := by
        norm_num [Complex.sub_re,Complex.sub_im] at ht' hsq
        nlinarith only [ht', hsq, hs, hproj]
      have him : z.im=0 := by rw [hre] at hs; nlinarith only [hs, sq_nonneg z.im]
      right
      apply Complex.ext <;> norm_num [hre,him]
  · rintro (rfl | rfl)
    · exact boundaryExample_contacts.1
    · exact boundaryExample_contacts.2

#print axioms boundaryExample_all_contacts

#print axioms boundaryExample_matrixW
#print axioms boundaryExample_contacts

end
end Anderson.General

