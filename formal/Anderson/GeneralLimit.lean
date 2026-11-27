import Anderson.GeneralGram
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter Topology
namespace Anderson.General
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- At a full-rank limit, membership in the span of a finite moving window is closed.
No convergence or boundedness hypothesis on mixing coefficients is used. -/
theorem mem_span_of_tendsto_window {α : Type*} {l : Filter α} [l.NeBot] {n : ℕ}
    {b : α → Fin n → H} {x : α → H} {b₀ : Fin n → H} {x₀ : H}
    (hb : ∀ i, Tendsto (fun t => b t i) l (𝓝 (b₀ i)))
    (hx : Tendsto x l (𝓝 x₀)) (hi : LinearIndependent ℝ b₀)
    (hm : ∀ᶠ t in l, x t ∈ Submodule.span ℝ (Set.range (b t))) :
    x₀ ∈ Submodule.span ℝ (Set.range b₀) := by
  by_contra hn
  have haug : LinearIndependent ℝ (Fin.snoc b₀ x₀ : Fin (n+1) → H) := hi.finSnoc hn
  have ht : Tendsto (fun t => (Fin.snoc (b t) (x t) : Fin (n+1) → H)) l
      (𝓝 (Fin.snoc b₀ x₀)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hx
    · simpa using hb j
  have he := ht.eventually haug.eventually
  obtain ⟨t,hs,hm'⟩ := (he.and hm).exists
  exact (linearIndependent_finSnoc.mp hs).2 hm'

#print axioms mem_span_of_tendsto_window
end
end Anderson.General
