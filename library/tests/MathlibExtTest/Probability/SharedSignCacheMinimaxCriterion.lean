/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SharedSignCacheMinimaxCriterion
import Mathlib.Tactic

/-! # Worst-stream covariance from reusing sketch signs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, p. 76. Vadhan estimates frequency energy with signed counters. For two squared counters on the same fixed stream,
sample the cache independently of the signs and use independent fair signs by key and trial
except for reuse on cached keys. -/

namespace SharedSignCacheMinimaxCriterionTest
open MathlibExt.Probability.SharedSignCacheMinimaxCriterion

example : let W := fun (i j : Bool) ↦ if i=j then (0:ℝ) else 1/2
    bill W (fun _ ↦ 1) (fun _ ↦ 1) = 1 ∧
    bill W (fun i ↦ if i then 2 else 0) (fun i ↦ if i then 2 else 0) = 0 := by
  norm_num [bill, dotProduct, Matrix.mulVec, Fintype.sum_bool]

end SharedSignCacheMinimaxCriterionTest
