import Anderson.GeneralEnergy
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.MetricSpace.Sequences

open Filter Topology
open scoped RealInnerProductSpace
namespace Anderson.General
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Finite tridiagonal Toeplitz energy on a list with first entry x. -/
def action (A : H →L[ℝ] H) (x : H) : List H → ℝ
  | [] => 2*⟪x,x⟫
  | y::ys => 2*⟪x,x⟫-2*⟪y,A x⟫ + action A y ys

private structure IsValue (A : H →L[ℝ] H) (n : ℕ) (S : H →ₗ[ℝ] H) : Prop where
  symm : ∀ x y, ⟪x,S y⟫ = ⟪y,S x⟫
  least : ∀ x l, l.length ≤ n → ⟪x,S x⟫ ≤ action A x l
  attained : ∀ x, ∃ l : List H, l.length ≤ n ∧ ⟪x,S x⟫ = action A x l

variable {A : H →L[ℝ] H}
private theorem IsValue.nonneg {n S} (h : IsValue A n S)
    (ha : ∀ x l, 0 ≤ action A x l) (x : H) : 0 ≤ ⟪x,S x⟫ := by
  obtain ⟨l,_,hl⟩ := h.attained x
  exact hl ▸ ha x l

private theorem IsValue.extend {n S} (h : IsValue A n S) (ha : ∀ x l, 0 ≤ action A x l) :
    ∃ T, IsValue A (n+1) T := by
  have hj (x y : H) : 0 ≤ 2*⟪x,x⟫-2*⟪y,A x⟫+⟪y,S y⟫ := by
    obtain ⟨l,_,hl⟩ := h.attained y
    rw [hl]; exact ha x (y::l)
  have hsym : S.IsSymmetric := by
    intro x y
    exact (real_inner_comm y (S x)).trans (h.symm y x)
  have hr (x : H) : A x ∈ LinearMap.range S := by
    rw [← hsym.adjoint_eq,← S.orthogonal_ker]
    apply (Submodule.mem_orthogonal _ _).mpr
    intro z hz
    change S z = 0 at hz
    have hh (t : ℝ) : 0 ≤ 0*(t*t)+(-2*⟪z,A x⟫)*t+2*⟪x,x⟫ := by
      have hh := hj x (t • z)
      simp only [map_smul,hz,smul_zero,inner_zero_right,real_inner_smul_left] at hh
      linarith only [hh]
    have hdisc := discrim_le_zero hh
    simp only [discrim,mul_zero,zero_mul,sub_zero] at hdisc
    nlinarith only [hdisc,sq_nonneg ⟪z,A x⟫]
  obtain ⟨R,hR⟩ := S.rangeRestrict.exists_rightInverse_of_surjective S.range_rangeRestrict
  let K := R.comp (A.toLinearMap.codRestrict S.range hr)
  have hK (x : H) : S (K x) = A x := by
    exact congrArg Subtype.val (LinearMap.congr_fun hR (⟨A x,hr x⟩ : S.range))
  let T : H →ₗ[ℝ] H := (2:ℝ) • LinearMap.id - K.adjoint.comp A.toLinearMap
  have hT (x y : H) : ⟪x,T y⟫ = 2*⟪x,y⟫-⟪K x,A y⟫ := by
    change ⟪x,(2:ℝ) • y - K.adjoint (A y)⟫ = _
    rw [inner_sub_right,real_inner_smul_right,K.adjoint_inner_right]
  have hmin (x y : H) : ⟪x,T x⟫ ≤ 2*⟪x,x⟫-2*⟪y,A x⟫+⟪y,S y⟫ := by
    have hh := h.nonneg ha (y-K x)
    simp only [map_sub,inner_sub_left,inner_sub_right] at hh
    rw [h.symm (K x) y,hK] at hh
    rw [hT]
    linarith only [hh]
  refine ⟨T,?_⟩
  constructor
  · intro x y; rw [hT,hT,← hK x,← hK y,h.symm,real_inner_comm x y]
  · intro x l hl
    cases l with
    | nil => simpa [action] using hmin x 0
    | cons y ys =>
      exact (hmin x y).trans (add_le_add_right (h.least y ys (by simpa using hl)) _)
  · intro x
    obtain ⟨l,hl,hval⟩ := h.attained (K x)
    refine ⟨(K x)::l,by simpa using hl,?_⟩
    rw [action,← hval,hK,hT]; ring

private theorem values_exist (ha : ∀ x l, 0 ≤ action A x l) (n : ℕ) : ∃ S, IsValue A n S := by
  induction n with
  | zero =>
    refine ⟨(2:ℝ) • LinearMap.id,?_⟩
    constructor
    · intro x y; simp [real_inner_smul_right,real_inner_comm x y]
    · intro x l hl
      have hl' : l=[] := List.length_eq_zero_iff.mp (by omega)
      simp [hl',action,real_inner_smul_right]
    · intro x; exact ⟨[],by simp,by simp [action,real_inner_smul_right]⟩
  | succ n ih =>
    obtain ⟨S,hS⟩ := ih
    exact hS.extend ha

/-- Finite-horizon minima decrease when a longer tail is allowed. A norm-convergent
subsequence of these symmetric operators yields the Ando block, including singular cases. -/
theorem ando_of_action_nonneg (ha : ∀ x l, 0 ≤ action A x l) : Nonempty (Ando A) := by
  choose S hS using values_exist ha
  let T (n : ℕ) := (S n).toContinuousLinearMap
  have hn (n : ℕ) : ‖T n‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_of_re_inner_le (by norm_num)
    intro x y hx hy
    change ⟪S n x,y⟫ ≤ 2
    have hplus := (hS n).least (x+y) [] (by simp)
    change ⟪x+y,S n (x+y)⟫ ≤ 2*⟪x+y,x+y⟫ at hplus
    rw [real_inner_self_eq_norm_sq] at hplus
    have hbound : ‖x+y‖ ≤ 2 := by linarith [norm_add_le x y]
    have hsquare := (sq_le_sq₀ (norm_nonneg (x+y)) (by norm_num : (0:ℝ)≤2)).mpr hbound
    have hminus := (hS n).nonneg ha (x-y)
    simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
      at hplus hminus
    rw [(hS n).symm x y] at hplus hminus
    rw [real_inner_comm y (S n x)]
    linarith
  let _ := FiniteDimensional.proper ℝ (H →L[ℝ] H)
  obtain ⟨B,_,φ,hφ,hB⟩ := (isCompact_closedBall (0 : H →L[ℝ] H) 2).tendsto_subseq
    (x := T) (fun n => by simpa [Metric.mem_closedBall] using hn n)
  have hv (x y : H) : Tendsto (fun n => ⟪x,S (φ n) y⟫) atTop (𝓝 ⟪x,B y⟫) := by
    have hc : Continuous (fun f : H →L[ℝ] H => ⟪x,f y⟫) := by fun_prop
    exact hc.continuousAt.tendsto.comp hB
  have hnext (x : H) : Tendsto (fun n => ⟪x,S (φ n+1) x⟫) atTop (𝓝 ⟪x,B x⟫) := by
    have hanti : Antitone (fun n => ⟪x,S n x⟫) := by
      intro i j hij
      obtain ⟨l,hl,heq⟩ := (hS i).attained x
      exact ((hS j).least x l (hl.trans hij)).trans_eq heq.symm
    have hlim := tendsto_atTop_ciInf hanti (show BddBelow (Set.range fun n => ⟪x,S n x⟫) from
      ⟨0,fun _ ⟨n,hn⟩ => hn ▸ (hS n).nonneg ha x⟩)
    have heq := tendsto_nhds_unique (hlim.comp hφ.tendsto_atTop) (hv x x)
    rw [← heq]
    exact hlim.comp (tendsto_atTop_mono' atTop
      (Eventually.of_forall (fun n => Nat.le_succ (φ n))) hφ.tendsto_atTop)
  refine ⟨⟨B,?_,?_⟩⟩
  · intro x y
    exact tendsto_nhds_unique (hv x y) ((hv y x).congr' (Eventually.of_forall fun n => (hS _).symm y x))
  · intro x y
    have hrow (n : ℕ) : ⟪x,S (n+1) x⟫ ≤ 2*⟪x,x⟫ - 2*⟪y,A x⟫ + ⟪y,S n y⟫ := by
      obtain ⟨l,hl,heq⟩ := (hS n).attained y
      rw [heq]; exact (hS (n+1)).least x (y::l) (by simpa using hl)
    have hh := le_of_tendsto_of_tendsto' (hnext x)
      ((hv y y).const_add (2*⟪x,x⟫-2*⟪y,A x⟫)) (fun n => hrow (φ n))
    linarith only [hh]

#print axioms ando_of_action_nonneg
end
end Anderson.General
