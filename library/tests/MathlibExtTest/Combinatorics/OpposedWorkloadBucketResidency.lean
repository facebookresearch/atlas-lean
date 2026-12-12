/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OpposedWorkloadBucketResidency
import Mathlib.Tactic

/-! # Robust two-workload residency with competing keys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary lookup and collisions, pp. 66–67. Vadhan discusses dictionary lookup and collisions. The choice of one resident among competing keys and its worst-workload optimum are proved here. -/

open MathlibExt.Combinatorics.OpposedWorkloadBucketResidency
namespace OpposedWorkloadBucketResidencyTest
-- One bucket with opposed equal weights balances at half residency.
example : guarantee (fun _ : Unit ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1/2)=1/2 := by norm_num [guarantee]
end OpposedWorkloadBucketResidencyTest
