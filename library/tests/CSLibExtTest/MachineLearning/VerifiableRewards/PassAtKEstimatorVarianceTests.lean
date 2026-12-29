/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.PassAtKEstimatorVariance
import Mathlib.Tactic

/-!
# Tests for the variance of the pass@k estimator

* With $n = k$ answers the variance is $\mathrm{pass@}k\,(1 - \mathrm{pass@}k)$.
* With groups of one the variance is $p(1 - p)/n$.
* With a thousand answers and groups of ten the variance is at most $1/400$, for every $p$.

The second example assumes $n \ge 1$; the other examples assume nothing.
-/

namespace CSLibExtTest.PassAtKEstimatorVariance

open Finset ProbabilityTheory Cslib.MachineLearning.VerifiableRewards
  Cslib.MachineLearning.VerifiableRewards.PassAtKEstimatorVariance
open scoped unitInterval

/-- With $n = k$ answers the estimate is the indicator of a success among them, of variance
$\mathrm{pass@}k\,(1 - \mathrm{pass@}k)$. -/
example (k : ℕ) (p : I) :
    Var[fun c ↦ passAtKEstimator k k c; Bin(k, p)] = passAtK k p * (1 - passAtK k p) := by
  rw [variance_passAtKEstimator le_rfl p, sum_eq_single k]
  · rw [hypergeometricReal_of_le le_rfl]
    simp only [Nat.choose_self, Nat.sub_self, Nat.cast_one, mul_one, div_one, one_mul, passAtK]
    rw [two_mul, Nat.add_sub_cancel]
    ring
  · intro j hj hjk
    have : k - j ≠ 0 := by have := mem_range.mp hj; omega
    rw [hypergeometricReal_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj)),
      Nat.sub_self, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero this)]
    simp
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self k)) h

/-- With one attempt per group the two bounds agree: the variance is $p(1 - p)/n$. -/
example (n : ℕ) (hn : 1 ≤ n) (p : I) :
    Var[fun c ↦ passAtKEstimator n 1 c; Bin(n, p)] = p * (1 - p) / n := by
  obtain ⟨h1, h2⟩ := variance_passAtKEstimator_bounds (k := 1) le_rfl hn p
  simp only [Nat.cast_one, one_pow, passAtK, pow_one] at h1 h2
  apply le_antisymm
  · calc _ ≤ 1 / (n : ℝ) * (1 - (1 - (p : ℝ))) * (1 - (1 - (1 - (p : ℝ)))) := h2
      _ = p * (1 - p) / n := by ring
  · calc (p : ℝ) * (1 - p) / n = 1 / n * p * (1 - p) ^ (2 - 1) := by ring
      _ ≤ _ := h1

/-- With a thousand answers and groups of ten the variance of the estimate is at most $1/400$, for
every success probability. -/
example (p : I) : Var[fun c ↦ passAtKEstimator 1000 10 c; Bin(1000, p)] ≤ 1 / 400 := by
  have h := (variance_passAtKEstimator_bounds (n := 1000) (k := 10) (by norm_num) (by norm_num)
    p).2
  refine h.trans ?_
  have hq : passAtK 10 p * (1 - passAtK 10 p) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (passAtK 10 p - 1 / 2)]
  push_cast
  nlinarith

end CSLibExtTest.PassAtKEstimatorVariance
