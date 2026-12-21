/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.TakagiDyadicIdentities
import MathlibExt.NumberTheory.TakagiDNodeDyadicValue
import MathlibExt.NumberTheory.TakagiDyadicDigitWeights

/-!
# The number of D-nodes as a binary digit-weight sum

For `n > 0` write `n = 2 ^ k + r` with `k = ⌊log₂ n⌋` and `r < 2 ^ k`. The number of D-nodes of
the divide-and-conquer tree on `n` leaves is `2 ^ k` times the Takagi value at `r / 2 ^ k`, and
the Takagi value at a dyadic rational is a weighted sum of the binary digits of `n`. Transferring
the weighted sum from the reals to the integers gives the digit-weight formula for the count.

## References

* Laura Monroe, *Takagi Function Identities on Dyadic Rationals*, Journal of Integer Sequences 27
  (2024), Article 24.2.7, Theorem 22.
-/

namespace MetaMathlibExt

open Finset

@[expose] public section

/-- **Binary-digit formula for the divide-and-conquer D-node count.** Let $\delta$ be the
divide-and-conquer D-node count and let $s_1(m)$ be the number of ones in the binary expansion
of $m$. For every integer $n > 0$, let $k = \lfloor \log_2 n \rfloor$ and let $n_j$ be the binary
digit of $n$ at $2^j$. Then
$$\delta(n) = \sum_{i=0}^{k-1} 2^i n_i \Big(k - i - 2 \sum_{j=i}^{k} n_j + 4\Big),$$
and also
$$\delta(n) = \sum_{i=0}^{k-1} 2^i n_i \Big(k - i - 2\, s_1(\lfloor n / 2^i \rfloor) + 4\Big).$$

The printed inner sum $\sum_{j=i}^k n_i$ is read as $\sum_{j=i}^k n_j$.

Source: Laura Monroe, *Takagi Function Identities on Dyadic Rationals*, Journal of Integer
Sequences 27 (2024), Article 24.2.7, Theorem 22 (`jis-2024-24.2.7-thm-22`). -/
public theorem dcDNodes_eq_sum_digit_weight (n : ℕ) (hn : 0 < n) :
    (dcDNodes n : ℤ) =
        ∑ i ∈ range (Nat.log 2 n),
          2 ^ i * ((n / 2 ^ i % 2 : ℕ) : ℤ) *
            ((Nat.log 2 n : ℤ) - i - 2 * ∑ j ∈ Icc i (Nat.log 2 n), ((n / 2 ^ j % 2 : ℕ) : ℤ) + 4) ∧
      (dcDNodes n : ℤ) =
        ∑ i ∈ range (Nat.log 2 n),
          2 ^ i * ((n / 2 ^ i % 2 : ℕ) : ℤ) *
            ((Nat.log 2 n : ℤ) - i - 2 * (Nat.digits 2 (n / 2 ^ i)).sum + 4) := by
  have hlo : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hhi : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  generalize hk : Nat.log 2 n = k at hlo hhi ⊢
  have hr : n - 2 ^ k < 2 ^ k := by rw [pow_succ] at hhi; omega
  have hn' : 2 ^ k + (n - 2 ^ k) = n := by omega
  have hτ := takagi_dyadic_eq_sum_digit_weight k (n - 2 ^ k) hr
  have hδ := takagi_dyadic_eq_dcDNodes_div k (n - 2 ^ k) hr.le
  rw [hn'] at hτ hδ
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have e1 : (dcDNodes n : ℝ) = ∑ i ∈ range k,
      2 ^ i * ((n / 2 ^ i % 2 : ℕ) : ℝ) *
        ((k : ℝ) - i - 2 * ∑ j ∈ Icc i k, ((n / 2 ^ j % 2 : ℕ) : ℝ) + 4) := by
    have h := hδ.symm.trans hτ.1
    field_simp at h
    exact h
  have e2 : (dcDNodes n : ℝ) = ∑ i ∈ range k,
      2 ^ i * ((n / 2 ^ i % 2 : ℕ) : ℝ) *
        ((k : ℝ) - i - 2 * (Nat.digits 2 (n / 2 ^ i)).sum + 4) := by
    have h := hδ.symm.trans hτ.2
    field_simp at h
    exact h
  constructor
  · refine Int.cast_injective (α := ℝ) ?_
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow,
      Int.cast_natCast, Int.cast_ofNat]
    exact e1
  · refine Int.cast_injective (α := ℝ) ?_
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow,
      Int.cast_natCast, Int.cast_ofNat]
    exact e2

end

end MetaMathlibExt
