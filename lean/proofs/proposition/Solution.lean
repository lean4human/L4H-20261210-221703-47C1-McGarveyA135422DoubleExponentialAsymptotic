-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S1.Recurrence.Asymptotic.McGarveyA135422

open Filter Finset
open D5.S1.Recurrence.Asymptotic.McGarveyA135422 (exponentShift sequence)
open scoped BigOperators Topology

private theorem mcGarveyA135422Recurrence {n : ℕ} (hn : 2 ≤ n) :
    sequence n = ∑ k ∈ Ico 1 n, sequence k ^ Nat.fib (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [sequence]
  exact Finset.sum_congr rfl fun k hk => by simp [(mem_Ico.mp hk).2]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro a ha hrec
  have hEq : ∀ n : ℕ, 1 ≤ n → a n = sequence n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h : n = 1
      · subst n
        rw [ha, sequence]
      · have hn₂ : 2 ≤ n := by omega
        rw [hrec n hn₂, mcGarveyA135422Recurrence hn₂]
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨hk₁, hkn⟩ := Finset.mem_Ico.mp hk
        rw [ih k hkn hk₁]
  change Tendsto (fun n : ℕ => Real.goldenRatio ^
    (Real.goldenRatio ^ ((n : ℝ) - exponentShift)) /
    (a n : ℝ)) atTop (𝓝 1)
  refine D5.S1.Recurrence.Asymptotic.McGarveyA135422.result.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp only [hEq n hn]
