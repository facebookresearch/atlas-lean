/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachinesHardness

/-! # Tests for the reduction to fixed-interval scheduling on eligible machines -/

namespace CSLibExtTest.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachines

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachines

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    fixedIntervalSchedulingEligibleMachinesDec :=
  satDec_polyManyOneRed_fixedIntervalSchedulingEligibleMachines

-- There is no compulsory job for an empty graph, not even a dummy vertex.
example : scheduleBits (encodeE 0 []) = bitEncode
    ((0, [], 0) : FixedIntervalSchedulingEligibleMachinesInstance) := by
  rw [scheduleBits_eq]
  rfl

-- A repeated edge creates separate tests in adjacent time slots, not a new color constraint.
example : FixedIntervalSchedulingEligibleMachinesFeasible (target 2 [(0, 1), (0, 1)]) := by
  apply (feasible_iff (by decide)).mpr
  exact ⟨fun v => if v = 0 then 0 else 1, by unfold ColProper; decide⟩

-- A self-loop blocks one of its tests whichever of the three machines the long job uses.
example : ¬ FixedIntervalSchedulingEligibleMachinesFeasible (target 1 [(0, 0)]) := by
  rw [feasible_iff (by decide)]
  simp [ColProper]

end CSLibExtTest.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachines
