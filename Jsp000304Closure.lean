import AbcConjecture.NumberFields.Effective.Main
import Jsp000304Core

namespace Jsp000304Closure

open AbcVojtaHyperbolicity Jsp000304Core

/-- JSP-000304 (Erdős Problem #368 — logarithmic lower bound on `P(n(n + 1))`):
    For every `c < 1 / Real.log 4`, all sufficiently large `n` have a prime divisor
    `p ∣ n * (n + 1)` with `p ≥ c * Real.log n`.
    Derived unconditionally as a direct corollary of `AbcNumberFields.abcQEff`. -/
theorem jsp_000304_largest_prime_factor_consecutive :
    ∀ c : ℝ, c < 1 / Real.log 4 → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ p : ℕ, p.Prime ∧ p ∣ n * (n + 1) ∧ c * Real.log (n : ℝ) ≤ (p : ℝ) :=
  jsp_000304_of_abcQEff AbcNumberFields.abcQEff

#print axioms jsp_000304_largest_prime_factor_consecutive

end Jsp000304Closure
