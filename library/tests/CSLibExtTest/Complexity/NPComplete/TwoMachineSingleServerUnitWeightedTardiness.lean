/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness

/-!
# Tests of the reduction to single-server weighted tardiness
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    twoMachineSingleServerUnitWeightedTardinessDec :=
  satDec_polyManyOneRed_twoMachineSingleServerUnitWeightedTardiness

-- Both a decoding failure and a zero-length task must be rejected.
example : reduce [] = [] := by decide

example : reduce (bitEncode (([(0, 1, 1)], 1) : TwoMachineSingleServerUnitInstance)) = [] := by
  decide

-- The empty job list with the noncanonical budget payload `[false]` decodes with bound two.
example : reduce [false, false] = bitEncode (([], 2) : TwoMachineSingleServerUnitInstance) := by
  decide

-- Keep repeated jobs distinct and carry through the low bits of the due date.
example : reduce (bitEncode (([(1, 2, 3), (1, 2, 3)], 1) : TwoMachineSingleServerUnitInstance)) =
    bitEncode (([(1, 2, 4), (1, 2, 4)], 1) : TwoMachineSingleServerUnitInstance) := by
  decide

end CSLibExtTest.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness
