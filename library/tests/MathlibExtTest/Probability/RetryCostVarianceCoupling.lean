/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RetryCostVarianceCoupling
import Mathlib.Tactic

/-! # Cost and failure dependence under independent retries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2, one-sided decisions and expected running time, pp. 19–21; §2.2.3, independent repetitions, pp. 22–23. Vadhan discusses randomized running times and repeated trials. Assuming the first two renewal identities for independent identically distributed cost and failure pairs, we solve for the mean and variance and optimize at fixed failure mass. -/

open MathlibExt.Probability.RetryCostVarianceCoupling
namespace RetryCostVarianceCouplingTest
-- Failures only on the expensive outcome give a higher failure-cost moment.
example : failedCost (fun _ : Bool ↦ 1/2) (fun i ↦ if i then 4 else 1)
    (fun i ↦ if i then 1 else 0)=2 := by norm_num [failedCost,Fintype.sum_bool]
end RetryCostVarianceCouplingTest
