import AbcConjecture.NumberFields.Foundations.Statement
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Jsp000304Core

open AbcVojtaHyperbolicity Real

/-- If every prime factor of `m` is at most `B`, then `rad(m) ≤ 4 ^ B`. -/
theorem natRadical_le_four_pow_of_primeFactors_le {m B : ℕ}
    (hB : ∀ p ∈ m.primeFactors, p ≤ B) :
    natRadical m ≤ 4 ^ B := by
  have hsub : m.primeFactors ⊆ (Finset.range (B + 1)).filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hB p hp)), Nat.prime_of_mem_primeFactors hp⟩
  have hle_prim : natRadical m ≤ primorial B := by
    unfold natRadical primorial
    refine Finset.prod_le_prod_of_subset_of_one_le hsub ?_
    intro p hp _
    exact (Finset.mem_filter.1 hp).2.one_lt.le
  exact hle_prim.trans (primorial_le_four_pow B)

/-- JSP-000304 (Erdős Problem #368 — logarithmic lower bound on the largest prime factor
    of `n(n + 1)`):
    For every `c < 1 / Real.log 4`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`,
    `n * (n + 1)` has a prime divisor `p ≥ c * Real.log n`. -/
theorem jsp_000304_of_abcQEff (h : AbcQEff) :
    ∀ c : ℝ, c < 1 / Real.log 4 → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ p : ℕ, p.Prime ∧ p ∣ n * (n + 1) ∧ c * Real.log (n : ℝ) ≤ (p : ℝ) := by
  rcases h with ⟨K, _, hK⟩
  intro c hc
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc_mul : c * Real.log 4 < 1 := (lt_div_iff₀ hlog4_pos).1 hc
  have hgap : 0 < 1 - c * Real.log 4 := by linarith
  by_cases hc0 : c ≤ 0
  · refine ⟨1, fun n hn => ⟨2, Nat.prime_two, ?_, ?_⟩⟩
    · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n + 1), by rw [hk]; ring⟩
      · exact ⟨n * (k + 1), by rw [hk]; ring⟩
    · have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have : c * Real.log (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 hlogn
      linarith
  have hc_pos : 0 < c := lt_of_not_ge hc0
  set m : ℕ := ⌈(2 * c * Real.log 4) / (1 - c * Real.log 4)⌉₊
  set ε : ℝ := 1 / ((m : ℝ) + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hε_pos : 0 < ε := by positivity
  have hε_bound : c * ε * Real.log 4 ≤ (1 - c * Real.log 4) / 2 := by
    have hceil : (2 * c * Real.log 4) / (1 - c * Real.log 4) ≤ (m : ℝ) := Nat.le_ceil _
    have hlt : (2 * c * Real.log 4) / (1 - c * Real.log 4) ≤ (m : ℝ) + 1 :=
      hceil.trans (by linarith)
    have hmul : 2 * c * Real.log 4 ≤ ((m : ℝ) + 1) * (1 - c * Real.log 4) :=
      (div_le_iff₀ hgap).1 hlt
    have hdiv : (2 * c * Real.log 4) / ((m : ℝ) + 1) ≤ 1 - c * Real.log 4 :=
      (div_le_iff₀ hm_pos).2 (by linarith)
    have heq : c * ε * Real.log 4 = ((2 * c * Real.log 4) / ((m : ℝ) + 1)) / 2 := by
      simp only [ε]; ring
    linarith
  have hη_pos : 0 < 1 - c * (1 + ε) * Real.log 4 := by
    have : c * (1 + ε) * Real.log 4 = c * Real.log 4 + c * ε * Real.log 4 := by ring
    linarith
  have habc : NatAt ε (K m : ℝ) := hK m
  set Kr : ℝ := max (K m : ℝ) 1
  have hKr_ge1 : 1 ≤ Kr := le_max_right _ _
  have hKr_pos : 0 < Kr := by positivity
  set N₀ : ℕ := max 2 (⌈Real.exp (Real.log Kr / (1 - c * (1 + ε) * Real.log 4))⌉₊ + 1)
  refine ⟨N₀, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hprod_ge2 : 2 ≤ n * (n + 1) := by nlinarith
  have hne_empty : (n * (n + 1)).primeFactors.Nonempty := by
    rw [Nat.nonempty_primeFactors]
    omega
  set P : ℕ := (n * (n + 1)).primeFactors.max' hne_empty
  have hP_mem : P ∈ (n * (n + 1)).primeFactors := Finset.max'_mem _ hne_empty
  have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors hP_mem
  have hP_dvd : P ∣ n * (n + 1) := Nat.dvd_of_mem_primeFactors hP_mem
  refine ⟨P, hP_prime, hP_dvd, ?_⟩
  have hrad_le : natRadical (n * (n + 1)) ≤ 4 ^ P :=
    natRadical_le_four_pow_of_primeFactors_le fun p hp => Finset.le_max' _ p hp
  have hkey := habc 1 n (n + 1) Nat.one_pos hn1 (Nat.coprime_one_left n) (by omega)
  have hn_le_abc : (n : ℝ) ≤ Kr * ((4 : ℝ) ^ (P : ℕ)) ^ (1 + ε) := by
    have h1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ Kr * (natRadical (n * (n + 1)) : ℝ) ^ (1 + ε) := by
      have hK_le : (K m : ℝ) ≤ Kr := le_max_left (K m : ℝ) 1
      have h' : ((n + 1 : ℕ) : ℝ) ≤ Kr * (natRadical (1 * n * (n + 1)) : ℝ) ^ (1 + ε) :=
        hkey.trans (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      simpa [one_mul] using h'
    have h3 : (natRadical (n * (n + 1)) : ℝ) ≤ (4 : ℝ) ^ (P : ℕ) := by
      have : ((natRadical (n * (n + 1)) : ℕ) : ℝ) ≤ ((4 ^ P : ℕ) : ℝ) := by
        exact_mod_cast hrad_le
      simpa [Nat.cast_pow] using this
    have h4 : (natRadical (n * (n + 1)) : ℝ) ^ (1 + ε) ≤ ((4 : ℝ) ^ (P : ℕ)) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h3 (by linarith)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h4 hKr_pos.le))
  have hlog_le : Real.log (n : ℝ) ≤ Real.log Kr + (1 + ε) * (P : ℝ) * Real.log 4 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpow_pos : (0 : ℝ) < ((4 : ℝ) ^ (P : ℕ)) ^ (1 + ε) := by positivity
    have hlog := Real.log_le_log hn_pos hn_le_abc
    rw [Real.log_mul hKr_pos.ne' hpow_pos.ne',
        Real.log_rpow (by positivity), Real.log_pow] at hlog
    linarith
  have hlogn_ge : Real.log Kr / (1 - c * (1 + ε) * Real.log 4) ≤ Real.log (n : ℝ) := by
    have hceil_le : Real.exp (Real.log Kr / (1 - c * (1 + ε) * Real.log 4)) ≤ (n : ℝ) := by
      have h1 : Real.exp (Real.log Kr / (1 - c * (1 + ε) * Real.log 4)) ≤
          (⌈Real.exp (Real.log Kr / (1 - c * (1 + ε) * Real.log 4))⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈Real.exp (Real.log Kr / (1 - c * (1 + ε) * Real.log 4))⌉₊ ≤ n := by
        have := (le_max_right 2 _).trans hn
        omega
      exact h1.trans (by exact_mod_cast h2)
    have hlog_exp := Real.log_le_log (Real.exp_pos _) hceil_le
    simpa [Real.log_exp] using hlog_exp
  have hlogK_le : Real.log Kr ≤ (1 - c * (1 + ε) * Real.log 4) * Real.log (n : ℝ) := by
    have := (div_le_iff₀ hη_pos).1 hlogn_ge
    linarith
  have hP_mul : c * (1 + ε) * Real.log 4 * Real.log (n : ℝ) ≤ (1 + ε) * (P : ℝ) * Real.log 4 := by
    linarith
  have hfac_pos : 0 < (1 + ε) * Real.log 4 := by positivity
  nlinarith

end Jsp000304Core
