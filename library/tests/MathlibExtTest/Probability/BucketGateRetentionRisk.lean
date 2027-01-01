/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BucketGateRetentionRisk
import Mathlib.Tactic

/-! # Variance of bucket-gated key retention

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3–3.5.4, hash tables and variance of sampled scores, pp. 66–69. Vadhan describes hash tables and expands sampled-score variances. The two-level retention design and its fixed-marginal optimum are proved here. -/

open MathlibExt.Probability.BucketGateRetentionRisk
namespace BucketGateRetentionRiskTest
-- With just two opposite nonzero scores in one bucket the pair premium is negative.
example : premium (fun _ : Bool ↦ ()) (fun i ↦ if i then 1 else -1)= -2 := by
  norm_num [premium,Fintype.sum_bool]
end BucketGateRetentionRiskTest
