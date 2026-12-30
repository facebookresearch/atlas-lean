/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardinessHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for hardness of weighted tardiness in the unit-time robot flow shop

The hardness check follows the test for `ParallelMachinesDeadlinesHardness`; the concrete
schedule checks follow the tests for `RobotFlowShopUnitWeightedTardinessDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardiness

example : Cslib.Complexity.NPHard robotFlowShopUnitWeightedTardinessDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_robotFlowShopUnitWeightedTardiness

-- The two occurrences of 1 can go on opposite sides of the pivot, meeting the bound exactly.
example : RobotFlowShopUnitWeightedTardinessFeasible
    ([(1, 5, 2), (2, 3, 2), (2, 3, 2)], 10) := by
  refine ⟨![![2, 0, 3], ![4, 3, 6]], ![3, 1, 4], ?_, by decide⟩
  unfold IsUnitRobotFlowShopSchedule UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
    SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule
  decide

-- For just one occurrence of 1, either order costs at least 4, above the bound of 3.
example : ¬ RobotFlowShopUnitWeightedTardinessFeasible ([(1, 4, 2), (2, 3, 2)], 3) := by
  rintro ⟨σ, ρ, ⟨-, ht, hs⟩, hc⟩
  have hp := ht 0
  have hi := ht 1
  have h := hs 0 1 (by decide)
  change (∑ i : Fin 2, _) ≤ 3 at hc
  rw [Fin.sum_univ_two] at hc
  simp [weight, dueDate, transportTime] at hp hi h hc
  omega

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardiness
