/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CappedSeedCollisionAllocation
import Mathlib.Tactic

/-! # Seed allocation for joint collision probability

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.1, Theorem 6.18 and seed-output collision analysis, pp. 179–181. Vadhan analyzes joint collisions for a uniform hash seed. Nonuniform capped seed design and its unique optimum are proved here. -/

namespace CappedSeedCollisionAllocationTest
open MathlibExt.Probability.CappedSeedCollisionAllocation
example : joint (fun i : Bool ↦ if i then 1/3 else 2/3)
    (fun i j : Bool ↦ if i then (if j then 1 else 0) else 1/2) = 1/3 := by
  norm_num [joint,Fintype.sum_bool]
end CappedSeedCollisionAllocationTest
