import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic

namespace Anderson.General
open scoped RealInnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The finite Toeplitz Gram pattern w^(i-j) below the diagonal is nonsingular.
This uses no finite-dimensional assumption on the ambient space. -/
theorem gram_independent (w : ℝ) (hw : 0 < w) (h1 : w < 1) (e : ℕ → H) (n : ℕ)
    (h : ∀ i j : ℕ, j ≤ i → i < n → ⟪e i, e j⟫ = w^(i-j)) :
    LinearIndependent ℝ (fun i : Fin n => e i.val) := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    have hi : LinearIndependent ℝ (fun i : Fin n => e i.val) :=
      ih (fun i j hj hii => h i j hj (by omega))
    have hnmem : e n ∉ Submodule.span ℝ (Set.range fun i : Fin n => e i.val) := by
      intro hn
      by_cases nz : n = 0
      · subst n
        have hz : e 0 = 0 := by simpa using hn
        have hh := h 0 0 (by omega) (by omega)
        simpa [hz] using hh
      · let d := e n - w • e (n-1)
        let f : H →ₗ[ℝ] ℝ := (innerSL ℝ d).toLinearMap
        have hker : Submodule.span ℝ (Set.range fun i : Fin n => e i.val) ≤ LinearMap.ker f := by
          apply Submodule.span_le.mpr
          rintro _ ⟨i,rfl⟩
          change ⟪d, e i.val⟫ = 0
          dsimp only [d]
          rw [inner_sub_left,real_inner_smul_left,
            h n i.val (by omega) (by omega),
            h (n-1) i.val (by omega) (by omega),
            show n-i.val = (n-1-i.val)+1 by omega, pow_succ]
          ring
        have hn0 := hker hn
        change ⟪d, e n⟫ = 0 at hn0
        dsimp only [d] at hn0
        rw [inner_sub_left,real_inner_smul_left,
          real_inner_comm (e n) (e (n-1))] at hn0
        have hnn := h n n (by omega) (by omega)
        have hnn₁ := h n (n-1) (by omega) (by omega)
        rw [Nat.sub_self,pow_zero] at hnn
        rw [show n-(n-1) = 1 by omega,pow_one] at hnn₁
        rw [hnn,hnn₁] at hn0
        have hp : 0 < (1-w)*(1+w) := mul_pos (by linarith) (by linarith)
        nlinarith only [hn0,hp]
    have hh := hi.finSnoc hnmem
    convert hh using 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp


theorem compression_pair {ι : Type*} (S : H →ₗ[ℝ] H) (e : ι → H)
    (he : ∀ i j, ⟪e i, S (e j)⟫ = ⟪e i, e j⟫)
    {x y : H} (hx : x ∈ Submodule.span ℝ (Set.range e))
    (hy : y ∈ Submodule.span ℝ (Set.range e)) :
    ⟪x, S y⟫ = ⟪x, y⟫ := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => ⟪x, S y⟫ = ⟪x, y⟫)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact he i j
  · intros; simp
  · intros; simp
  · intro x y z _ _ _ h₁ h₂
    simp only [inner_add_left,h₁,h₂]
  · intro x y z _ _ _ h₁ h₂
    simp only [map_add,inner_add_right,h₁,h₂]
  · intro r x y _ _ h
    simp only [real_inner_smul_left,h]
  · intro r x y _ _ h
    simp only [map_smul,real_inner_smul_right,h]

/-- An operator whose compression is the identity fixes every vector in the
intersection of the subspace with the image of that same subspace. -/
theorem compression_intersection_fixed {ι : Type*} (S : H →ₗ[ℝ] H) (e : ι → H)
    (he : ∀ i j, ⟪e i, S (e j)⟫ = ⟪e i, e j⟫)
    {x y : H} (hx : x ∈ Submodule.span ℝ (Set.range e))
    (hy : y ∈ Submodule.span ℝ (Set.range e)) (hxy : S y = x) :
    S x = x := by
  have hd : x-y ∈ Submodule.span ℝ (Set.range e) := Submodule.sub_mem _ hx hy
  have h := compression_pair S e he hd hy
  rw [hxy] at h
  have hh : ⟪x-y,x-y⟫ = 0 := by rw [inner_sub_right,h,sub_self]
  have h0 : x-y = 0 := by
    by_contra hn
    have hn' := real_inner_self_pos.mpr hn
    rw [hh] at hn'
    exact (lt_irrefl _ hn')
  have heq := sub_eq_zero.mp h0
  rw [← heq] at hxy
  exact hxy

end
end Anderson.General
