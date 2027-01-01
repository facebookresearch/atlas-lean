/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Combinatorics.Enumerative.CentralBinomHarmonicSums
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.CentralBinomEvenHarmonicRecurrence
import MathlibExt.Combinatorics.Enumerative.CentralBinomHarmonicRecurrence

/-!
# Recurrence for central binomial sums with odd harmonic numbers

Since $O_k = H_{2k} - H_k/2$, subtracting half the ordinary harmonic recurrence from
its even-index counterpart cancels the alternating sum of the unweighted moments.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

/-- **Recurrence for central binomial sums with odd harmonic numbers.** For a natural number $n$,
let $O_m = \sum_{i=1}^{m} 1/(2i-1)$ be the odd harmonic numbers, $c_n = \binom{2n}{n}/4^n$, and
for natural $r$ let $S_r(n) = \sum_{k=0}^{n} \binom{2k}{k} 4^{-k} k^r$ and
$S_r^O(n) = \sum_{k=0}^{n} \binom{2k}{k} 4^{-k} k^r O_k$, with $0^0 = 1$. Then
$$S_0^O(n) = c_n \big((2n+1) O_n - 2n\big),$$
and for every $r \ge 1$
$$(2r+1) S_r^O(n) = n^r c_n \big((2n+1) O_n + 1\big) - S_r(n) +
2 \sum_{j=1}^{r-1} \binom{r}{j+1} (-1)^{j+1} S_{r-j}^O(n).$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Theorem 1 (`integers-2026-A109-thm-1`). -/
public theorem centralBinomPowSum_oddHarmonic_recursion (n : ℕ) :
    centralBinomPowSum oddHarmonic 0 n =
        (n.centralBinom : ℚ) / 4 ^ n * ((2 * n + 1) * oddHarmonic n - 2 * n) ∧
      ∀ r : ℕ, 1 ≤ r →
        (2 * r + 1) * centralBinomPowSum oddHarmonic r n =
          (n : ℚ) ^ r * ((n.centralBinom : ℚ) / 4 ^ n) * ((2 * n + 1) * oddHarmonic n + 1) -
            centralBinomPowSum 1 r n +
            2 * ∑ j ∈ Icc 1 (r - 1),
              ((r.choose (j + 1) : ℕ) : ℚ) * (-1) ^ (j + 1) *
                centralBinomPowSum oddHarmonic (r - j) n := by
  have moments (r : ℕ) : centralBinomPowSum oddHarmonic r n =
      centralBinomPowSum (fun k => harmonic (2 * k)) r n - centralBinomPowSum harmonic r n / 2 := by
    simp only [centralBinomPowSum, oddHarmonic_eq_harmonic, mul_sub, ← mul_div_assoc,
      sum_sub_distrib, ← sum_div]
  obtain ⟨he₀, he, _⟩ := centralBinomPowSum_harmonic_two_mul_recursion n
  obtain ⟨h₀, h⟩ := centralBinomPowSum_harmonic_recursion n
  constructor
  · rw [moments, oddHarmonic_eq_harmonic]
    linear_combination he₀ - h₀ / 2
  · intro r hr
    simp only [moments, oddHarmonic_eq_harmonic, mul_sub, ← mul_div_assoc, sum_sub_distrib,
      ← sum_div]
    linear_combination he r hr - h r hr / 2

end

end MetaMathlibExt
