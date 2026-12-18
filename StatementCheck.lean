import Solution

open Finset Filter Topology
namespace StatementCheck

/-- The public problem's definition, independently restated for the import test. -/
noncomputable def delta (N : ℕ) : ℝ :=
  sInf {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Icc 1 N, x = |1 - ∑ n ∈ A, (1 : ℝ) / n|}

theorem same : delta = Erdos311.delta := rfl

theorem original_exact :
    ¬ ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun N : ℕ => -Real.log (delta N) / N) atTop (𝓝 c) :=
  Erdos311.negationOfPin

end StatementCheck

#print StatementCheck.original_exact
#print axioms StatementCheck.same
#print axioms StatementCheck.original_exact
