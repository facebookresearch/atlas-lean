/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DeleteOneRatioMonotonicity
import Mathlib.Tactic

/-! # Delete-one effects on a self-normalized mean

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, finite oracle averages, p. 24. Vadhan studies averages of finite oracle scores. The weighted delete-one identity and its ordering consequences are proved here. -/

open MathlibExt.Probability.DeleteOneRatioMonotonicity
namespace DeleteOneRatioMonotonicityTest
-- With scores 0 and 1 and weights 1 and 3, pooling favors the heavier observation.
example : Finset.univ.centerMass (fun b : Bool ↦ if b then (3 : ℝ) else 1)
    (fun b ↦ if b then (1 : ℝ) else 0)=3/4 := by
  norm_num [Finset.centerMass,Fintype.sum_bool]
end DeleteOneRatioMonotonicityTest
