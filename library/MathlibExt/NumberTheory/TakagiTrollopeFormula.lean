/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.NumberTheory.TakagiDyadicHammingSum

/-!
# Trollope's formula via the Takagi function

For natural numbers `k` and `r` with `r < 2 ^ k`, the cumulative sum of the binary digit sums
of `0, 1, …, 2 ^ k + r - 1` equals `n log₂ n / 2` plus a correction term in `x = r / 2 ^ k` and
the dyadic Takagi value `takagiNewdef r (k - 1)`, where `n = 2 ^ k + r`.

The proof rewrites the second form of the cumulative digit-sum identity
`sum_hammingWeight_range_eq_takagi_dcDNodes` using
`log₂ (2 ^ k + r) = k + log₂ (1 + r / 2 ^ k)`.

## References

* Laura Monroe, *Takagi Function Identities on Dyadic Rationals*,
  Journal of Integer Sequences 27 (2024), Article 24.2.7, Corollary 30.
* J. R. Trollope, *An explicit expression for binary digital sums*,
  Mathematics Magazine 41 (1968), no. 1, 21–25.
-/

namespace MetaMathlibExt

open Finset

/-- **Trollope's formula via the Takagi function.** For a natural number $m$, write $s_1(m)$ for
the sum of the binary digits of $m$ and $S_1(m) = \sum_{i=0}^{m-1} s_1(i)$. Let $k$ and $r$ be
natural numbers with $r < 2^k$, and put $n = 2^k + r$ and $x = r / 2^k$. Write $\tau(x)$ for
the Takagi value of the dyadic presentation $r / 2^k$. Then

$$S_1(n) = \frac{n \log_2 n}{2} + 2^{k-1} \left(2x - \tau(x) - (1 + x) \log_2 (1 + x)\right).$$

Source: Laura Monroe, *Takagi Function Identities on Dyadic Rationals*, Journal of Integer
Sequences 27 (2024), Article 24.2.7, Corollary 30 (`jis-2024-24.2.7-cor-30`). -/
public theorem sum_hammingWeight_range_eq_trollope (k r : ℕ) (hr : r < 2 ^ k) :
    ((∑ i ∈ range (2 ^ k + r), (Nat.digits 2 i).sum : ℕ) : ℝ) =
      ((2 ^ k + r : ℕ) : ℝ) * Real.logb 2 ((2 ^ k + r : ℕ) : ℝ) / 2 +
        2 ^ k / 2 *
          (2 * ((r : ℝ) / 2 ^ k) - takagiNewdef r ((k : ℤ) - 1) -
            (1 + (r : ℝ) / 2 ^ k) * Real.logb 2 (1 + (r : ℝ) / 2 ^ k)) := by
  have h := (sum_hammingWeight_range_eq_takagi_dcDNodes k r hr).2.1
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hx : (0 : ℝ) < 1 + (r : ℝ) / 2 ^ k := by positivity
  have hr' : (2 ^ k : ℝ) * ((r : ℝ) / 2 ^ k) = r := by field_simp
  have hn : ((2 ^ k + r : ℕ) : ℝ) = 2 ^ k * (1 + (r : ℝ) / 2 ^ k) := by
    push_cast
    linear_combination -hr'
  have hlog : Real.logb 2 ((2 ^ k + r : ℕ) : ℝ) = k + Real.logb 2 (1 + (r : ℝ) / 2 ^ k) := by
    rw [hn, Real.logb_mul h2.ne' hx.ne', Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    simp
  rw [h, hlog]
  push_cast
  linear_combination (Real.logb 2 (1 + (r : ℝ) / 2 ^ k) / 2 - 1) * hr'

end MetaMathlibExt
