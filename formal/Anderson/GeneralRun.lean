import Anderson.GeneralCompact
import Mathlib.Geometry.Euclidean.Projection

open EuclideanGeometry
open scoped RealInnerProductSpace
namespace Anderson.General
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def mix {n : ℕ} (v : Fin (n+1) → H) : H :=
  orthogonalProjection (affineSpan ℝ (Set.range v)) (0:H)

theorem mix_mem {n : ℕ} (v : Fin (n+1) → H) : mix v ∈ affineSpan ℝ (Set.range v) :=
  (orthogonalProjection _ (0:H)).property

theorem mix_orth {n : ℕ} (v : Fin (n+1) → H) (j : Fin (n+1)) :
    ⟪mix v,v j⟫ = ⟪mix v,mix v⟫ := by
  let s := affineSpan ℝ (Set.range v)
  have hv : v j ∈ s := subset_affineSpan ℝ _ ⟨j,rfl⟩
  have hd : v j - mix v ∈ s.direction := s.vsub_mem_direction hv (mix_mem v)
  have ho : mix v ∈ s.directionᗮ := by
    simpa [mix,s] using orthogonalProjection_vsub_mem_direction_orthogonal s (0:H)
  simpa [inner_sub_right,sub_eq_zero] using Submodule.inner_left_of_mem_orthogonal hd ho

/-- Ordinary, undamped AA(m). Nat subtraction only repeats r₀ during startup,
which leaves the affine span of the available residuals unchanged. -/
def residual (W : H →L[ℝ] H) (m : ℕ) (r₀ : H) : ℕ → H
  | 0 => r₀
  | n+1 => W (mix fun j : Fin (m+1) => residual W m r₀ (n-j.val))
termination_by n => n
decreasing_by omega

def mixed (W : H →L[ℝ] H) (m : ℕ) (r₀ : H) (n : ℕ) : H :=
  mix fun j : Fin (m+1) => residual W m r₀ (n-j.val)

theorem residual_succ (W : H →L[ℝ] H) (m : ℕ) (r₀ : H) (n : ℕ) :
    residual W m r₀ (n+1) = W (mixed W m r₀ n) := by rw [residual,mixed]

theorem mixed_zero (W : H →L[ℝ] H) (m : ℕ) (r₀ : H) : mixed W m r₀ 0 = r₀ := by
  have hh := mix_mem (fun j : Fin (m+1) => residual W m r₀ (0-j.val))
  simpa only [mixed,Nat.zero_sub, residual.eq_1, Set.range_const, AffineSubspace.mem_affineSpan_singleton] using hh

theorem residual_zero_absorbing (W : H →L[ℝ] H) (m : ℕ) (r₀ : H) {n : ℕ}
    (hn : residual W m r₀ n = 0) (d : ℕ) : residual W m r₀ (n+d) = 0 := by
  induction d with
  | zero => simpa using hn
  | succ d ih =>
    rw [← Nat.add_assoc,residual_succ]
    let f (j : Fin (m+1)) := residual W m r₀ (n+d-j.val)
    have hz : (0:H) ∈ affineSpan ℝ (Set.range f) :=
      subset_affineSpan ℝ _ ⟨0,by simpa [f] using ih⟩
    have hmix : mix f = 0 := orthogonalProjection_eq_self_iff.mpr hz
    change W (mix f) = 0
    rw [hmix,map_zero]

def scaled (A : H →L[ℝ] H) (w : ℝ) (m : ℕ) (r₀ : H) (n : ℕ) : H :=
  (w^n)⁻¹ • mixed (w • A) m r₀ n

variable (A : H →L[ℝ] H) (w : ℝ) (hw : 0 < w) (m : ℕ) (r₀ : H)
include hw in
theorem restore_mixed (n : ℕ) : w^n • scaled A w m r₀ n = mixed (w • A) m r₀ n := by
  simp [scaled,smul_smul,pow_ne_zero _ hw.ne']

include hw in
theorem residual_scaled (n : ℕ) :
    residual (w • A) m r₀ (n+1) = w^(n+1) • A (scaled A w m r₀ n) := by
  rw [residual_succ,smul_apply,← restore_mixed A w hw m r₀ n,map_smul,
    smul_smul,pow_succ,mul_comm]

include hw in
theorem ordinary_rules : WindowRules A w m (scaled A w m r₀) := by
  let W := w • A
  let u := scaled A w m r₀
  constructor
  · intro i j hj hd
    have hh := mix_orth (fun t : Fin (m+1) => residual W m r₀ (i+1-t.val))
      (⟨i-j,by omega⟩ : Fin (m+1))
    change ⟪mixed W m r₀ (i+1), residual W m r₀ (i+1-(i-j))⟫ =
      ⟪mixed W m r₀ (i+1), mixed W m r₀ (i+1)⟫ at hh
    rw [show i+1-(i-j)=j+1 by omega] at hh
    dsimp only [W] at hh
    rw [residual_scaled A w hw,← restore_mixed A w hw] at hh
    simp only [real_inner_smul_left,real_inner_smul_right] at hh
    rw [mul_left_comm (w^(j+1)) (w^(i+1))] at hh
    have hh' := mul_left_cancel₀ (pow_ne_zero (i+1) hw.ne') hh
    apply mul_left_cancel₀ (pow_ne_zero (j+1) hw.ne')
    rw [hh',show w^(i+1) = w^(j+1)*w^(i-j) by rw [← pow_add]; congr 1; omega]
    ring
  · intro b
    let V := Submodule.span ℝ (Set.range fun j : Fin (m+1) => A (u (b+j.val)))
    have hs : Submodule.span ℝ (Set.range (fun j : Fin (m+1) =>
        residual W m r₀ (b+m+1-j.val))) ≤ V := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      let d : Fin (m+1) := ⟨m-j.val,by omega⟩
      have heq : b+m+1-j.val=b+d.val+1 := by dsimp [d]; omega
      change residual (w • A) m r₀ (b+m+1-j.val) ∈ V
      rw [heq,residual_scaled A w hw]
      exact V.smul_mem _ (Submodule.subset_span ⟨d,rfl⟩)
    exact V.smul_mem _ (hs (affineSpan_subset_span (mix_mem _)))

end
end Anderson.General
