/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum

/-!
# Factorial moments of the binomial law

For a random variable $X$ with the binomial law $\operatorname{Bin}(n, p)$, the expectation of
$\binom{X}{k}$ is $\binom{n}{k} p^k$, and the expectation of $\binom{n - X}{k}$, the same moment
for the number of failures, is $\binom{n}{k} (1 - p)^k$. Both follow from the identity
$\binom{n}{c}\binom{c}{k} = \binom{n}{k}\binom{n - k}{c - k}$ and the binomial theorem.

## Main results

* The algebraic identity
  $\sum_{c=0}^{n} \binom{n}{c}\binom{c}{k} x^c y^{n-c} = \binom{n}{k} x^k (x + y)^{n-k}$ in a
  commutative semiring, and its reflection with $\binom{n-c}{k}$.
* The factorial moments $\mathbb{E}\binom{X}{k} = \binom{n}{k} p^k$ and
  $\mathbb{E}\binom{n - X}{k} = \binom{n}{k} (1 - p)^k$ of $X \sim \operatorname{Bin}(n, p)$.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ProbabilityTheory unitInterval

-- The sum over `c` of `C(n, c) C(c, k) x ^ c y ^ (n - c)` is `C(n, k) x ^ k (x + y) ^ (n - k)`, for
-- all `n` and `k` (both sides vanish when `k > n`).
theorem sum_choose_mul_choose_mul_pow_mul_pow {R : Type*} [CommSemiring R] (x y : R) (n k : ℕ) :
    ∑ c ∈ range (n + 1), (n.choose c : R) * c.choose k * x ^ c * y ^ (n - c) =
      n.choose k * x ^ k * (x + y) ^ (n - k) := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero, zero_mul, zero_mul]
    refine sum_eq_zero fun c hc => ?_
    rw [Nat.choose_eq_zero_of_lt (n := c) (k := k) (by have := mem_range.mp hc; omega),
      Nat.cast_zero, mul_zero, zero_mul, zero_mul]
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    rw [show k + m + 1 = k + (m + 1) by omega, sum_range_add, Nat.add_sub_cancel_left,
      add_pow, mul_sum]
    have h0 : ∑ c ∈ range k, ((k + m).choose c : R) * c.choose k * x ^ c * y ^ (k + m - c) = 0 :=
      sum_eq_zero fun c hc => by
        rw [Nat.choose_eq_zero_of_lt (mem_range.mp hc), Nat.cast_zero, mul_zero, zero_mul,
          zero_mul]
    rw [h0, zero_add]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hc : (k + m).choose (k + j) * (k + j).choose k = (k + m).choose k * m.choose j := by
      rw [Nat.choose_mul (Nat.le_add_right k j)]
      simp
    have hc' : ((k + m).choose (k + j) : R) * (k + j).choose k = (k + m).choose k * m.choose j := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hc
    have hsub : k + m - (k + j) = m - j := by omega
    rw [hsub, pow_add]
    calc ((k + m).choose (k + j) : R) * (k + j).choose k * (x ^ k * x ^ j) * y ^ (m - j)
        = (((k + m).choose (k + j) : R) * (k + j).choose k) * (x ^ k * x ^ j * y ^ (m - j)) := by
          ring
      _ = ((k + m).choose k * m.choose j) * (x ^ k * x ^ j * y ^ (m - j)) := by rw [hc']
      _ = _ := by ring

-- The reflected identity: the sum over `c` of `C(n, c) C(n - c, k) x ^ c y ^ (n - c)` is
-- `C(n, k) y ^ k (x + y) ^ (n - k)`.
theorem sum_choose_mul_choose_sub_mul_pow_mul_pow {R : Type*} [CommSemiring R] (x y : R)
    (n k : ℕ) :
    ∑ c ∈ range (n + 1), (n.choose c : R) * (n - c).choose k * x ^ c * y ^ (n - c) =
      n.choose k * y ^ k * (x + y) ^ (n - k) := by
  rw [← sum_range_reflect, add_comm x y, ← sum_choose_mul_choose_mul_pow_mul_pow y x n k]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show n + 1 - 1 - j = n - j by omega, Nat.choose_symm hj', Nat.sub_sub_self hj']
  ring

namespace ProbabilityTheory

variable {n : ℕ} {p : I}

/-- **Factorial moments of the binomial law.** Let $n, k \ge 0$ be integers, let $p \in [0, 1]$,
and let $X$ have the binomial law $\operatorname{Bin}(n, p)$, which gives each $c \in \{0, \dots,
n\}$ the probability $\binom{n}{c} p^c (1 - p)^{n - c}$. Then

$$\mathbb{E}\binom{X}{k} = \binom{n}{k} p^k,$$

where $\binom{c}{k} = 0$ for $k > c$; both sides are $0$ when $k > n$. -/
theorem integral_choose_binomial (k : ℕ) :
    ∫ c, (c.choose k : ℝ) ∂Bin(n, p) = n.choose k * (p : ℝ) ^ k := by
  rw [integral_binomial, ← Nat.range_succ_eq_Iic]
  have h := sum_choose_mul_choose_mul_pow_mul_pow (p : ℝ) (1 - p) n k
  rw [add_sub_cancel, one_pow, mul_one] at h
  rw [← h]
  refine sum_congr rfl fun c _ => ?_
  simp only [smul_eq_mul]
  ring

/-- **Factorial moments of the number of failures of a binomial law.** Let $n, k \ge 0$ be
integers, let $p \in [0, 1]$, and let $X$ have the binomial law $\operatorname{Bin}(n, p)$, the
number of successes among $n$ independent trials that each succeed with probability $p$. Then the
number of failures $n - X$ satisfies

$$\mathbb{E}\binom{n - X}{k} = \binom{n}{k} (1 - p)^k,$$

where $\binom{m}{k} = 0$ for $k > m$; both sides are $0$ when $k > n$. -/
theorem integral_choose_sub_binomial (k : ℕ) :
    ∫ c, ((n - c).choose k : ℝ) ∂Bin(n, p) = n.choose k * (1 - (p : ℝ)) ^ k := by
  rw [integral_binomial, ← Nat.range_succ_eq_Iic]
  have h := sum_choose_mul_choose_sub_mul_pow_mul_pow (p : ℝ) (1 - p) n k
  rw [add_sub_cancel, one_pow, mul_one] at h
  rw [← h]
  refine sum_congr rfl fun c _ => ?_
  simp only [smul_eq_mul]
  ring

end ProbabilityTheory
