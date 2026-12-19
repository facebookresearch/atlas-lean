/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AdaptiveRestartCostRatios
import Mathlib.Tactic

/-! # Restart cutoffs for zero-error randomized algorithms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2, discussion of Las Vegas expected running time and Definition 2.15, pp. 20–21. Vadhan distinguishes zero-error random running time from bounded-error algorithms. The cutoff cost ratio and adaptive finite-horizon certificate are proved here. -/

open MathlibExt.Probability.AdaptiveRestartCostRatios Finset
namespace AdaptiveRestartCostRatiosTest
-- Half of fresh runs take one unit and half take ten. A one-unit cutoff costs two per
-- eventual success, rather than 11/2 for waiting the full ten units on one attempt.
private def times (b : Bool) : ℕ := if b then 1 else 10
private noncomputable def A := attempt times (fun _ ↦ 1/2) (by intro; norm_num)
  (by norm_num [Fintype.sum_bool])
example : (A 1).cost/(A 1).success = 2 ∧ (A 10).cost/(A 10).success = 11/2 := by
  norm_num [A,attempt,times,Fintype.sum_bool]
example : eval (fun _ ↦ A 1) Attempt.cost 2 [] = 3/2 ∧
    eval (fun _ ↦ A 1) Attempt.success 2 [] = 3/4 := by
  norm_num [eval,A,attempt,times,Fintype.sum_bool]
end AdaptiveRestartCostRatiosTest
