/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IntervalWeightedAverageAudit
import Mathlib.Tactic

/-! # Normalized averages with interval weights

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Definition 3.29, p. 71. Vadhan estimates a uniform oracle average. The interval-weight uncertainty and exact extremal ratio certificates are local and give no sampling tail guarantee. -/

open MathlibExt.Probability.IntervalWeightedAverageAudit Finset
namespace IntervalWeightedAverageAuditTest
-- Each of the three weights is between 1 and 2. The largest possible mean of (0,1,4)
-- is 9/4, using high weight on the score 4 only. No all-high or all-low choice attains it.
private def x : Fin 3 → ℝ := ![0,1,4]
example : ∀ w : Fin 3 → ℝ, (∀ i, 1 ≤ w i ∧ w i ≤ 2) → Finset.univ.centerMass w x ≤ 9/4 := by
  apply (certificate (fun _ ↦ 1) (fun _ ↦ 2) x (by norm_num) (by norm_num [Fin.sum_univ_succ]) _).mpr
  norm_num [vertex,x,Fin.sum_univ_succ]
example : Finset.univ.centerMass (![1,1,2] : Fin 3 → ℝ) x = 9/4 := by norm_num [Finset.centerMass, smul_eq_mul, x,Fin.sum_univ_succ]
end IntervalWeightedAverageAuditTest
