import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

open scoped ComplexInnerProductSpace ComplexConjugate BigOperators
open Module Module.End

namespace Anderson.General
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem iso_eigen_norm {U : E →ₗ[ℂ] E}
    (hU : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y)
    {x : E} (hx : x ≠ 0) {z : ℂ} (hz : U x = z • x) : ‖z‖ = 1 := by
  have hn : ‖U x‖ = ‖x‖ := (U.isometryOfInner hU).norm_map x
  rw [hz, norm_smul] at hn
  exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr hx)) (hn.trans (one_mul ‖x‖).symm)

private theorem iso_eigen_inner {U : E →ₗ[ℂ] E}
    (hU : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y)
    {x : E} {z : ℂ} (hz : U x = z • x) (y : E) :
    inner ℂ x (U y) = z * inner ℂ x y := by
  by_cases hx : x = 0
  · simp [hx]
  have h1 := iso_eigen_norm hU hx hz
  calc
    _ = (z * conj z) * inner ℂ x (U y) := by rw [Complex.mul_conj', h1]; norm_num
    _ = z * inner ℂ (U x) (U y) := by rw [hz, inner_smul_left]; ring
    _ = _ := by rw [hU]

variable [FiniteDimensional ℂ E]

/-- A finite complex isometry admits a positive discrete spectral measure for any unit
vector. Each atom belongs to the actual point spectrum and the identity holds for all powers. -/
theorem isometry_spectral_measure (U : E →ₗ[ℂ] E)
    (hU : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) (x : E) (hx : ‖x‖ = 1) :
    ∃ (s : Finset ℂ) (p : ℂ → ℝ),
      (∀ z ∈ s, ‖z‖ = 1 ∧ ∃ y : E, y ≠ 0 ∧ U y = z • y) ∧
      (∀ z ∈ s, 0 ≤ p z) ∧ (∑ z ∈ s, p z) = 1 ∧
      ∀ j : ℕ, (inner ℂ x ((U ^ j) x)).re = ∑ z ∈ s, p z * (z ^ j).re := by
  classical
  let V (i : Eigenvalues U) := eigenspace U (i : ℂ)
  have ho : OrthogonalFamily ℂ (fun i => V i) fun i => (V i).subtypeₗᵢ := by
    rintro i l hil ⟨v,hv⟩ ⟨b,hb⟩
    have he := iso_eigen_inner hU (mem_eigenspace_iff.mp hv) b
    rw [mem_eigenspace_iff.mp hb, inner_smul_right] at he
    exact (mul_eq_mul_right_iff.mp he).resolve_left (fun h => hil (Subtype.ext h.symm))
  let G := ⨆ i, V i
  have hi (v : E) (hv : v ∈ Gᗮ) : U v ∈ Gᗮ := by
    change v ∈ (⨆ i, V i)ᗮ at hv
    change U v ∈ (⨆ i, V i)ᗮ
    rw [← Submodule.iInf_orthogonal] at hv ⊢
    simp only [Submodule.mem_iInf] at hv ⊢
    intro i y hy
    rw [iso_eigen_inner hU (mem_eigenspace_iff.mp hy), hv i y hy, mul_zero]
  have hc : Gᗮ = ⊥ := by
    by_contra hn
    let : Nontrivial Gᗮ := Submodule.nontrivial_iff_ne_bot.mpr hn
    obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (U.restrict hi)
    obtain ⟨y,hy,hne⟩ := hz.exists_hasEigenvector
    have he : U y.val = z • y.val := congrArg Subtype.val (mem_eigenspace_iff.mp hy)
    have hne' : y.val ≠ 0 := fun h => hne (Subtype.ext h)
    let i : Eigenvalues U := ⟨z, hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr he, hne'⟩⟩
    have hyG : y.val ∈ G := (le_iSup V i) (mem_eigenspace_iff.mpr he)
    exact hne' (inner_self_eq_zero.mp (y.prop y.val hyG))
  have hsum := ho.isInternal_iff.mpr hc
  let D := hsum.isometryL2OfOrthogonalFamily ho
  have hrep (b : PiLp 2 fun i => V i) : D.symm b = ∑ i, (b i : E) :=
    hsum.isometryL2OfOrthogonalFamily_symm_apply ho b
  have hD (v : E) (i : Eigenvalues U) : D (U v) i = (i : ℂ) • D v i := by
    suffices ∀ b : PiLp 2 fun i => V i,
        U (D.symm b) = D.symm (WithLp.toLp 2 fun i => (i : ℂ) • b i) by
      simpa only [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]
        using congrArg (fun y => D y i) (this (D v))
    intro b
    simp only [hrep, map_sum, SetLike.val_smul]
    exact Finset.sum_congr rfl fun i _ => mem_eigenspace_iff.mp (b i).prop
  have hpow (j : ℕ) (i : Eigenvalues U) : D ((U ^ j) x) i = (i : ℂ)^j • D x i := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_apply_eq_comp, hD, ih, smul_smul, pow_succ']
  let p (z : ℂ) : ℝ := if h : HasEigenvalue U z then ‖D x ⟨z,h⟩‖ ^ 2 else 0
  let incl : Eigenvalues U ↪ ℂ := ⟨fun i => i.val, Subtype.val_injective⟩
  let s := Finset.univ.map incl
  have hs (j : ℕ) : (inner ℂ x ((U ^ j) x)).re = ∑ z ∈ s, p z * (z ^ j).re := by
    rw [← D.inner_map_map, PiLp.inner_apply, Complex.re_sum, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hpow, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change (i.val ^ j * ((‖(D x) i‖ : ℂ) ^ 2)).re = p i.val * (i.val ^ j).re
    have hpi : p i.val = ‖(D x) i‖ ^ 2 := dite_eq_left (show HasEigenvalue U i.val from i.prop)
    rw [hpi, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  refine ⟨s, p, ?_, ?_, ?_, hs⟩
  · intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨y,hy,hne⟩ := HasEigenvalue.exists_hasEigenvector (show HasEigenvalue U i.val from i.prop)
    exact ⟨iso_eigen_norm hU hne (mem_eigenspace_iff.mp hy), y, hne, mem_eigenspace_iff.mp hy⟩
  · intro z _
    dsimp [p]
    split <;> positivity
  · simpa [hx, inner_self_eq_norm_sq_to_K] using (hs 0).symm

#print axioms isometry_spectral_measure

end
end Anderson.General
