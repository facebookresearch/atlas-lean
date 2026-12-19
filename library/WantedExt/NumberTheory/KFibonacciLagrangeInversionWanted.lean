/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.Binomial
public import MathlibExt.NumberTheory.FibonacciBinomialSum
public import MathlibExt.NumberTheory.KFibonacciAlternatingBinomial
public import MathlibExt.NumberTheory.KFibonacciBinomialTruncation
public import MathlibExt.NumberTheory.KFibonacciTruncatedRecurrence
public import MathlibExt.NumberTheory.GoldenRatioBinomialSeries
public import MathlibExt.NumberTheory.KFibonacciLagrangeInversionLagrangeInversionFormulaAnalytic
public import MathlibExt.NumberTheory.KFibonacciLagrangeInversionHasSumChooseDivTwoPowKFibonacciRoot
public import MathlibExt.NumberTheory.KFibonacciLagrangeInversionKFibonacciRootPowEqBinomialSeries

/-!
# Lagrange inversion and the `k`-Fibonacci numbers

Statements from Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1
(arXiv `2307.14763`).

For `k ≥ 2` the `k`-Fibonacci sequence `F` has `F 0 = ⋯ = F (k - 2) = 0`, `F (k - 1) = 1`
and `F (n + k) = F n + ⋯ + F (n + k - 1)`.
The dominant root `ρ_k` of `x ^ k = x ^ (k - 1) + ⋯ + 1` is the unique positive real root
of that equation; it is characterized here by `0 < α` and `α ^ k = ∑ i < k, α ^ i`.

The paper's binomial coefficient `binom(a, b)` (`a, b ∈ ℤ`) is the falling-factorial
quotient for `b ≥ 0`, which is `Ring.choose` over `ℤ`. Negative lower indices only occur as
`binom(a, -1)` in the first term of a sum; in every statement below that term is `0` under
the stated hypotheses, and it is written as `0` (an `if` on the summation index).

The theorem `kFibonacci_root_pow_eq_binomial_series` is proved in
`MathlibExt.NumberTheory.KFibonacciLagrangeInversionKFibonacciRootPowEqBinomialSeries`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Difference binomial series at the $k$-Fibonacci root.** Let $k \ge 2$ be a natural number
and $\rho > 0$ a real number with $\rho^k = 1 + \rho + \cdots + \rho^{k-1}$, and for an integer
$x$ and a natural number $j$ let $\binom{x}{j} = x(x-1)\cdots(x-j+1)/j!$. For every natural number
$n \ne 1$ the series below converges absolutely and
$$
2^{n-2} \sum_{\ell \ge 0} \left(\binom{(k+1)\ell - n}{\ell} - \binom{(k+1)\ell - n}{\ell - 1}\right)
2^{-(k+1)\ell} = \frac{\rho - 1}{(k+1)\rho - 2k} \rho^{n-1},
$$
where the term $\binom{(k+1)\ell - n}{\ell - 1}$ is taken to be $0$ for $\ell = 0$.

Source: Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1, Theorem 8
(`jis-2024-24.1.1-thm-8`), with `As_n^{(k)}` from equation (8). -/
public theorem_wanted hasSum_binomial_series_kFibonacci_asymptotic (k n : ℕ) (hk : 2 ≤ k)
    (hn : n ≠ 1) (α : ℝ) (hα : 0 < α) (hroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) :
    HasSum (fun ℓ : ℕ => (2 : ℝ) ^ ((n : ℤ) - 2) *
        ((Ring.choose (((k + 1) * ℓ : ℕ) - (n : ℤ)) ℓ -
          (if ℓ = 0 then 0 else Ring.choose (((k + 1) * ℓ : ℕ) - (n : ℤ)) (ℓ - 1)) : ℤ) : ℝ) /
        2 ^ ((k + 1) * ℓ))
      ((α - 1) / ((k + 1) * α - 2 * k) * α ^ ((n : ℤ) - 1))

end

end MetaMathlibExt
