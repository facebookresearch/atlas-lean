/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.BinomialPolynomialRescale

/-!
# Alternating binomial sum with weights $2^{2k}/(k+1)$

For every natural number $n$, the alternating sum of $\binom{n}{k} 2^{2k}/(k+1)$ with signs
$(-1)^{n-k}$ equals the even-index sum of $\binom{n}{2k} 2^{2k}/(2k+1)$
(`sum_neg_one_pow_sub_choose_four_pow_div_succ`).
-/

namespace MetaMathlibExt

open Finset

-- This is `sum_choose_two_pow_div_succ_one_sub_pow_mul_pow` at `x = -1`, read in `ℚ`.
/-- **Alternating sum of $\binom{n}{k} 2^{2k}/(k+1)$.** For every natural number $n$, the
following identity holds in $\mathbb{Q}$:

$$\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} \frac{2^{2k}}{k+1}
= \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \frac{2^{2k}}{2k+1}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Proposition 6 (`integers-2026-A19-prop-6`). -/
public theorem sum_neg_one_pow_sub_choose_four_pow_div_succ (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * 2 ^ (2 * k) / (k + 1) =
      ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℚ) * 2 ^ (2 * k) / (2 * k + 1) := by
  -- At `x = -1` the factor `1 - x` is `2`, so its powers combine with `2 ^ k` into `2 ^ (2 * k)`.
  have h := sum_choose_two_pow_div_succ_one_sub_pow_mul_pow n (-1)
  rw [show (1 : ℂ) - -1 = 2 by norm_num] at h
  have hC : ∑ k ∈ range (n + 1), (-1 : ℂ) ^ (n - k) * (n.choose k : ℂ) * 2 ^ (2 * k) / (k + 1) =
      ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℂ) * 2 ^ (2 * k) / (2 * k + 1) := by
    convert h using 1
    · refine sum_congr rfl fun k _ => ?_
      ring
    · refine sum_congr rfl fun k _ => ?_
      ring
  apply Rat.cast_injective (α := ℂ)
  push_cast
  exact hC

end MetaMathlibExt
