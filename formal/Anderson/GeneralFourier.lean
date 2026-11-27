import Anderson.GeneralStorage
import Anderson.GeneralSpectrum
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Data.List.GetD

open MeasureTheory AddCircle Finset Complex
open scoped ComplexInnerProductSpace
namespace Anderson.General
noncomputable section
private abbrev Tor := AddCircle (1:ℝ)
private abbrev μ := (haarAddCircle : Measure Tor)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def signal (n : ℕ) (x : ℕ → E) (t : Tor) : E :=
  ∑ i ∈ range n, fourier (i:ℤ) t • x i

private theorem signal_cont (n : ℕ) (x : ℕ → E) : Continuous (signal n x) := by
  unfold signal; fun_prop

private theorem char_orth (i j : ℕ) :
    (∫ t : Tor, fourier (j:ℤ) t * (starRingEnd ℂ) (fourier (i:ℤ) t) ∂μ) =
      if i=j then 1 else 0 := by
  have hh := orthonormal_iff_ite.mp (orthonormal_fourier (T := 1)) (i:ℤ) (j:ℤ)
  simpa only [fourierLp,MeasureTheory.ContinuousMap.inner_toLp,Int.natCast_inj] using hh

/-- The Fourier coefficient of the mixed inner product of two finite signals. -/
private theorem moment (n h : ℕ) (x y : ℕ → E) :
    (∫ t : Tor, fourier (h:ℤ) t * inner ℂ (signal n x t) (signal n y t) ∂μ) =
      ∑ j ∈ range n, if j+h<n then inner ℂ (x (j+h)) (y j) else 0 := by
  let F (j i : ℕ) (t : Tor) := (fourier ((j+h:ℕ):ℤ) t *
    (starRingEnd ℂ) (fourier (i:ℤ) t)) * inner ℂ (x i) (y j)
  have hf (j i : ℕ) : Continuous (F j i) := by unfold F; fun_prop
  have ex (t : Tor) : fourier (h:ℤ) t * inner ℂ (signal n x t) (signal n y t) =
      ∑ j ∈ range n, ∑ i ∈ range n, F j i t := by
    simp only [signal,inner_sum,sum_inner,inner_smul_left,inner_smul_right,mul_sum]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    simp only [F,Nat.cast_add,fourier_add]; ring
  simp_rw [ex]
  rw [integral_finsetSum _ (fun j _ =>
    (continuous_finsetSum _ (fun i _ => hf j i)).integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun i _ => (hf j i).integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [F,integral_mul_const,char_orth,ite_mul,one_mul,zero_mul]
  simp

private theorem shift_sum_le (B : E →L[ℂ] E)
    (hB : ∀ z, ‖inner ℂ z (B z)‖ ≤ ‖z‖^2) (n : ℕ) (x : ℕ → E) (hx : x n=0) :
    (∑ j ∈ range n, (inner ℂ (x (j+1)) (B (x j))).re) ≤ ∑ j ∈ range n, ‖x j‖^2 := by
  let f (t : Tor) := signal n x t
  let g (t : Tor) := fourier (1:ℤ) t * inner ℂ (f t) (B (f t))
  let d (t : Tor) := inner ℂ (f t) (f t)
  have hf : Continuous f := signal_cont _ _
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hd : Continuous d := hf.inner hf
  have hgle (t : Tor) : (g t).re ≤ (d t).re := by
    refine (Complex.re_le_norm _).trans ?_
    simp only [g,d,norm_mul,inner_self_eq_norm_sq_to_K]
    rw [show ‖fourier (1:ℤ) t‖ = 1 from Circle.norm_coe _, one_mul]
    change ‖inner ℂ (f t) (B (f t))‖ ≤ (((‖f t‖:ℝ):ℂ)^2).re
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
    exact hB (f t)
  have hm := integral_mono (μ := μ) ((Complex.continuous_re.comp hg).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((Complex.continuous_re.comp hd).integrable_of_hasCompactSupport
    (.of_compactSpace _)) hgle
  change (∫ t, RCLike.re (g t) ∂μ) ≤ ∫ t, RCLike.re (d t) ∂μ at hm
  rw [integral_re (hg.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_re (hd.integrable_of_hasCompactSupport (.of_compactSpace _))] at hm
  have hdiag : (∫ t, d t ∂μ) = ∑ j ∈ range n, inner ℂ (x j) (x j) := by
    calc
      _ = ∑ j ∈ range n, if j<n then inner ℂ (x j) (x j) else 0 := by
        simpa only [d,f,Nat.cast_zero,fourier_zero,one_mul,Nat.add_zero] using moment n 0 x x
      _ = _ := sum_congr rfl fun j hj => ite_eq_left (mem_range.mp hj)
  have hcross : (∫ t, g t ∂μ) = ∑ j ∈ range n, inner ℂ (x (j+1)) (B (x j)) := by
    have he (t : Tor) : B (f t) = signal n (fun j => B (x j)) t := by
      simp [signal,f]
    calc
      _ = ∑ j ∈ range n, if j+1<n then inner ℂ (x (j+1)) (B (x j)) else 0 := by
        simpa only [g,he,f,Nat.cast_one] using moment n 1 x (fun j => B (x j))
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        split_ifs with h
        · rfl
        · have hz : j+1=n := by rw [mem_range] at hj; omega
          simp [hz,hx]
  rw [hdiag,hcross] at hm
  simpa [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow] using hm

private theorem action_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (x : H) (l : List H) : action A x l =
    ∑ j ∈ range (l.length+1),
      (2*inner ℝ ((x::l).getD j 0) ((x::l).getD j 0) -
       2*inner ℝ ((x::l).getD (j+1) 0) (A ((x::l).getD j 0))) := by
  induction l generalizing x with
  | nil => simp [action]
  | cons y ys ih =>
    rw [action,ih y,List.length_cons]
    conv_rhs => rw [sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero]
    ring

/-- The complex numerical radius bounds the real tridiagonal forms at every finite horizon. -/
theorem action_nonneg_of_num {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hw : 0 < matrixW M) (x : RV d) (l : List (RV d)) :
    0 ≤ action ((matrixW M)⁻¹ • realOp M) x l := by
  let w := matrixW M
  let B := ((w⁻¹:ℝ):ℂ) • complexOp M
  let A := w⁻¹ • realOp M
  have hB (z : CV d) : ‖inner ℂ z (B z)‖ ≤ ‖z‖^2 := by
    change ‖inner ℂ z (((w⁻¹:ℝ):ℂ) • complexOp M z)‖ ≤ ‖z‖^2
    rw [inner_smul_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw),
      ← div_eq_inv_mul]
    exact (div_le_iff₀ hw).mpr (by simpa [mul_comm,w] using num_bound M z)
  let y (j : ℕ) := (x::l).getD j 0
  have hy : embed (y (l.length+1)) = 0 := by
    have hz : y (l.length+1) = 0 := List.getD_eq_default _ _ (by simp)
    rw [hz]; ext i; simp [embed]
  have h := shift_sum_le B hB (l.length+1) (fun j => embed (y j)) hy
  have hAB (v : RV d) : B (embed v) = embed (A v) := by
    change ((w⁻¹:ℝ):ℂ) • complexOp M (embed v) = embed (w⁻¹ • realOp M v)
    rw [embed_real_smul,embed_apply]
  simp only [hAB,embed_inner,Complex.ofReal_re,embed_norm] at h
  rw [action_sum]
  change 0 ≤ ∑ j ∈ range (l.length+1), (2*inner ℝ (y j) (y j)-2*inner ℝ (y (j+1)) (A (y j)))
  rw [sum_sub_distrib,← mul_sum,← mul_sum]
  simp only [real_inner_self_eq_norm_sq]
  linarith only [h]

#print axioms action_nonneg_of_num

end
end Anderson.General
