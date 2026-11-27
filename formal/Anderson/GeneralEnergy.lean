import Anderson.GeneralLimit
import Mathlib.Algebra.QuadraticDiscriminant

open Filter Topology
open scoped RealInnerProductSpace
namespace Anderson.General
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The sole certificate inequality says that the self-adjoint block
[2I-S, -A*; -A, S] is positive semidefinite. -/
structure Ando (A : H →L[ℝ] H) where
  S : H →L[ℝ] H
  symm : ∀ x y, ⟪x, S y⟫ = ⟪y, S x⟫
  pos : ∀ x y, 0 ≤ 2 * ⟪x,x⟫ - ⟪x,S x⟫ + ⟪y,S y⟫ - 2 * ⟪y,A x⟫

variable {A : H →L[ℝ] H} (C : Ando A)

def Ando.energy (x : H) : ℝ := 2 * ⟪x,x⟫ - ⟪x,C.S x⟫

theorem Ando.energy_nonneg (x : H) : 0 ≤ C.energy x := by
  simpa [Ando.energy] using C.pos x 0

theorem Ando.energy_le (x : H) : C.energy x ≤ 2 * ‖x‖^2 := by
  have h : 0 ≤ ⟪x,C.S x⟫ := by simpa using C.pos 0 x
  simpa [Ando.energy, real_inner_self_eq_norm_sq] using sub_le_self (2*⟪x,x⟫) h

theorem Ando.energy_smul (b : ℝ) (x : H) : C.energy (b • x) = b^2*C.energy x := by
  simp only [Ando.energy, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

theorem Ando.energy_cont : Continuous C.energy := by unfold Ando.energy; fun_prop

theorem Ando.image_sq (x : H) : ‖A x‖^2 ≤ 2*C.energy x := by
  have h := C.pos x ((1/2 : ℝ) • A x)
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right] at h
  have hb := C.energy_nonneg (A x)
  rw [← real_inner_self_eq_norm_sq]
  unfold Ando.energy at *
  linarith

theorem Ando.decrease {x y : H} (h : ⟪y,A x⟫ = ⟪y,y⟫) : C.energy y ≤ C.energy x := by
  have hh := C.pos x y
  rw [h] at hh
  unfold Ando.energy
  linarith

/-- A zero-loss edge satisfies both block kernel equations, in weak form. -/
theorem Ando.kernel {x y : H} (ho : ⟪y,A x⟫ = ⟪y,y⟫) (he : C.energy x = C.energy y) :
    A x = C.S y ∧ ∀ z, ⟪y,A z⟫ = 2*⟪x,z⟫ - ⟪x,C.S z⟫ := by
  have hzero : 2*⟪x,x⟫ - ⟪x,C.S x⟫ + ⟪y,C.S y⟫ - 2*⟪y,A x⟫ = 0 := by
    rw [ho]; unfold Ando.energy at he; linarith
  constructor
  · apply ext_inner_left ℝ
    intro z
    have hpol (t : ℝ) : 0 ≤ ⟪z,C.S z⟫*(t*t) + (2*(⟪z,C.S y⟫-⟪z,A x⟫))*t + 0 := by
      have hh := C.pos x (y+t • z)
      simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
        real_inner_smul_right] at hh
      rw [C.symm y z] at hh
      linarith only [hh,hzero]
    have hh := discrim_le_zero hpol
    simp only [discrim,mul_zero,sub_zero] at hh
    have := sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
    linarith
  · intro z
    have hpol (t : ℝ) : 0 ≤ C.energy z*(t*t) +
        (2*(2*⟪x,z⟫-⟪x,C.S z⟫-⟪y,A z⟫))*t + 0 := by
      have hh := C.pos (x+t • z) y
      simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
        real_inner_smul_right] at hh
      rw [C.symm z x, real_inner_comm x z] at hh
      unfold Ando.energy
      linarith only [hh,hzero]
    have hh := discrim_le_zero hpol
    simp only [discrim,mul_zero,sub_zero] at hh
    have := sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
    linarith

end
end Anderson.General
