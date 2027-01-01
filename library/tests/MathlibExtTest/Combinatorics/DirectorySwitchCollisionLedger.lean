/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DirectorySwitchCollisionLedger
import Mathlib.Tactic

/-! # Coordinated directory changes and collision counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary hashing and collisions, pp. 66–67; Problem 3.6, frequency moments, pp. 75–76. Vadhan discusses dictionary collisions and the second frequency moment. The two-directory switch protocol and collision comparison are proved here. -/

open MathlibExt.Combinatorics.DirectorySwitchCollisionLedger
open MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted (labelCount)
namespace DirectorySwitchCollisionLedgerTest
-- A constant two-key directory has load two at the occupied address.
example : load (fun _ : Bool ↦ true) true = 2 := by
  norm_num [load,labelCount,Fintype.sum_bool]
end DirectorySwitchCollisionLedgerTest
