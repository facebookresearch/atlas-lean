/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardinessMemNP

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness

open BitstringEncoding

example : twoMachineSingleServerUnitWeightedTardinessDec ∈ Cslib.Complexity.NP :=
  twoMachineSingleServerUnitWeightedTardiness_mem_NP

-- A job with setup 2, weight 3 and due date 1 costs 6 when started at zero.
private def oneJob : List Bool := bitEncode (([(2, 3, 1)], 6) : TwoMachineSingleServerUnitInstance)

private def record (indices costs : List ℕ) : List Bool :=
  bitEncode ((indices, costs, [0], [0]) : List ℕ × List ℕ × List ℕ × List ℕ)

example : check (ctx oneJob (record [0, 1] [0, 6])) = true := by decide +kernel

-- An understated cost, a missing terminal index and an invalid input are all rejected.
example : check (ctx oneJob (record [0, 1] [0, 5])) = false := by decide
example : check (ctx oneJob (record [0] [0, 6])) = false := by decide
example : check (ctx [true] (record [0, 1] [0, 6])) = false := by decide

-- Overlapping positive setups are not allowed, even when the jobs are on different machines.
example : check (ctx (bitEncode (([(1, 0, 0), (1, 0, 0)], 0) : TwoMachineSingleServerUnitInstance))
    (bitEncode (([0, 1, 2], [0, 0, 0], [0, 1], [0, 0]) : List ℕ × List ℕ × List ℕ × List ℕ))) =
    false := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness
