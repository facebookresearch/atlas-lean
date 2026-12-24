/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WalkAffinityLocalLoss
import Mathlib.Tactic

/-! # Local loss of walk path affinity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite transition rows and powers, pp. 35–36. Vadhan studies powers of finite graph transition matrices. The two-kernel path affinity and its exact loss criterion are proved here. -/

open MathlibExt.Probability.WalkAffinityLocalLoss
namespace WalkAffinityLocalLossTest
-- Disjoint deterministic initial steps give disjoint length-one path laws.
example : path (fun _ j : Bool ↦ if j then (1:ℝ) else 0) 1 1 false (fun _ ↦ true)=1 ∧
    path (fun _ j : Bool ↦ if j then (0:ℝ) else 1) 1 1 false (fun _ ↦ true)=0 := by norm_num [path]
end WalkAffinityLocalLossTest
