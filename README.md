# JSP-000304 (Erdős #368): Logarithmic Lower Bound on $P(n(n+1))$ (Lean 4)

Formal Lean 4 proof of the logarithmic lower bound for **`JSP-000304`** (Erdős Problem #368): for every $c < \frac{1}{\log 4}$, all sufficiently large $n \in \mathbb{N}$ admit a prime divisor $p \mid n(n+1)$ with

$$p \ge c \log n.$$

> **Scope note:** This proves an unconditional $\Omega(\log n)$ lower bound on the largest prime factor $P(n(n+1))$ via `AbcNumberFields.abcQEff` and Mathlib's `primorial_le_four_pow` (exponentially improving the unconditional $(\log\log n)^2 / \log\log\log n$ record of Pasten 2024). Erdős conjectured $P(n(n+1)) \gg (\log n)^2$, which remains beyond classical *abc*.

## Architecture

- **`Jsp000304Core.lean`** (original): proves $\operatorname{rad}(m) \le 4^B$ whenever every prime factor of $m$ is at most $B$ (via Mathlib's `primorial_le_four_pow`), and deduces $P(n(n+1)) \ge c \log n$ for all sufficiently large $n$ and every $c < 1/\log 4$ from `AbcVojtaHyperbolicity.AbcQEff`.
- **`Jsp000304Closure.lean`**: instantiates `jsp_000304_of_abcQEff` with `AbcNumberFields.abcQEff` from [`constantterm/gln`](https://github.com/constantterm/gln) (commit `9924a353b78b2920c20fdf585ae0e302d6206451`, Apache-2.0) in Lean 4 (`v4.34.1`).

## Verification

Compiled against `constantterm/gln@9924a353b78b2920c20fdf585ae0e302d6206451` (`lake build Jsp000304Closure`, exit code 0, zero errors, zero warnings, zero `sorry`/`admit`/custom axioms):

```text
'Jsp000304Closure.jsp_000304_largest_prime_factor_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Attribution & License

Licensed under the Apache License, Version 2.0 (see `LICENSE` and `NOTICE`). Upstream effective *abc* (`AbcNumberFields.abcQEff`) is imported from [`constantterm/gln`](https://github.com/constantterm/gln) under Apache-2.0.
