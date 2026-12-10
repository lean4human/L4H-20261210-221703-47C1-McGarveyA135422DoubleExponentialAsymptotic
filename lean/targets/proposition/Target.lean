import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators Topology

def wishpool_target_prop : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 1 →
    (∀ n : ℕ, 2 ≤ n →
      a n = ∑ k ∈ Finset.Ico 1 n, a k ^ Nat.fib (n - k)) →
    let c : ℝ :=
      4 + Real.log (Real.sqrt 5 * Real.log Real.goldenRatio / Real.log 4) /
        Real.log Real.goldenRatio
    Filter.Tendsto
      (fun n : ℕ => Real.goldenRatio ^ (Real.goldenRatio ^ ((n : ℝ) - c)) /
        (a n : ℝ))
      Filter.atTop (𝓝 1)
