import Anderson.BoundaryDefs
import Anderson.BoundaryExtractUnitary

open scoped ComplexInnerProductSpace BigOperators
open Module

namespace Anderson.General
noncomputable section

/-- A stationary real orbit produces a positive measure on actual unit eigenvalues of
the normalized complexification. The complex span of its iterates is invariant, and
pairwise Gram stationarity makes the restriction inner-product preserving. -/
theorem phaseMoments_of_orbitMoments {d m : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (h : OrbitMoments ((matrixW M)⁻¹ • realOp M) (matrixW M) m) :
    PhaseMoments (normComplex M) (matrixW M) m := by
  classical
  let A := (matrixW M)⁻¹ • realOp M
  let T := normComplex M
  obtain ⟨v,hv,hs,hm⟩ := h
  let r (i : ℕ) : RV d := (A ^ i) v
  let X (i : ℕ) : CV d := embed (r i)
  have step (i : ℕ) : T (X i) = X (i + 1) := by
    dsimp only [X, r]
    rw [pow_succ', mul_apply_eq_comp]
    change (((matrixW M)⁻¹ : ℝ) : ℂ) • complexOp M (embed ((A ^ i) v)) =
      embed ((matrixW M)⁻¹ • realOp M ((A ^ i) v))
    rw [embed_real_smul, embed_apply]
  have hle (i l : ℕ) (hil : i ≤ l) :
      inner ℝ (r (i+1)) (r (l+1)) = inner ℝ (r i) (r l) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hil
    rw [show i+j+1=i+1+j by omega]
    exact (hs (i+1) j).trans (hs i j).symm
  have hpair (i l : ℕ) : inner ℂ (X (i+1)) (X (l+1)) = inner ℂ (X i) (X l) := by
    simp only [X, embed_inner, Complex.ofReal_inj]
    rcases le_total i l with hil | hli
    · exact hle i l hil
    · rw [real_inner_comm (r (l+1)) (r (i+1)), real_inner_comm (r l) (r i)]
      exact hle l i hli
  let K := Submodule.span ℂ (Set.range X)
  have inv (x : CV d) (hx : x ∈ K) : T x ∈ K := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [step]
      exact Submodule.subset_span (Set.mem_range_self _)
    | zero => rw [map_zero]; exact K.zero_mem
    | add x y hx hy ihx ihy => rw [map_add]; exact K.add_mem ihx ihy
    | smul c x hx ih => rw [map_smul]; exact K.smul_mem c ih
  let U := T.toLinearMap.restrict inv
  have isom (x y : K) : inner ℂ (U x) (U y) = inner ℂ x y := by
    change inner ℂ (T x.val) (T y.val) = inner ℂ x.val y.val
    exact Submodule.span_induction₂
      (p := fun x y _ _ => inner ℂ (T x) (T y) = inner ℂ x y)
      (by rintro _ _ ⟨i,rfl⟩ ⟨l,rfl⟩; rw [step, step]; exact hpair i l)
      (by simp) (by simp)
      (by intro x y z hx hy hz h1 h2; simp only [map_add, inner_add_left, h1, h2])
      (by intro x y z hx hy hz h1 h2; simp only [map_add, inner_add_right, h1, h2])
      (by intro c x y hx hy hh; simp only [map_smul, inner_smul_left, hh])
      (by intro c x y hx hy hh; simp only [map_smul, inner_smul_right, hh]) x.prop y.prop
  let x : K := ⟨X 0, Submodule.subset_span (Set.mem_range_self 0)⟩
  have hx : ‖x‖ = 1 := by
    change ‖embed ((A ^ 0) v)‖ = 1
    simpa only [embed_norm, pow_zero, one_apply_eq_self] using hv
  have hp (j : ℕ) : (((U ^ j) x : K) : CV d) = X j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change T (((U ^ j) x : K) : CV d) = X (j+1)
      rw [ih, step]
  obtain ⟨s,p,he,hn,ht,hspec⟩ := isometry_spectral_measure U isom x hx
  refine ⟨s,p,?_,hn,ht,?_⟩
  · intro z hz
    obtain ⟨hz1,y,hy,hTy⟩ := he z hz
    exact ⟨hz1, y.val, fun h => hy (Subtype.ext h), congrArg Subtype.val hTy⟩
  · intro j hj hmj
    rw [← hspec]
    change (inner ℂ (X 0) (((U ^ j) x : K) : CV d)).re = (matrixW M)^j
    rw [hp]
    simpa only [X, r, pow_zero, one_apply_eq_self, embed_inner, Complex.ofReal_re]
      using hm j hj hmj

#print axioms phaseMoments_of_orbitMoments

end
end Anderson.General
