/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCostsMemNP

/-!
# Tests of the cost filter for cumulative-cost sequencing with costs in {-1, 0, 1}

The filter accepts an instance whose costs `p - q` are `1`, `-1` and `0`, rejects costs `2` and
`-2` and an undecodable bit string, and sends a rejected instance to `[]`.
-/

namespace CSLibExtTest.Complexity.NPComplete.TernaryCostsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost
  (SequencingToMinimizeMaximumCumulativeCostInstance)
open MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCosts

example : sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec ∈ Cslib.Complexity.NP :=
  sequencingToMinimizeMaximumCumulativeCostTernaryCosts_mem_NP

private def ternary : SequencingToMinimizeMaximumCumulativeCostInstance :=
  ([(1, 0), (0, 1), (0, 0)], [(0, 1)], (1, 0))

private def costTwo : SequencingToMinimizeMaximumCumulativeCostInstance := ([(2, 0)], [], (0, 0))

private def costMinusTwo : SequencingToMinimizeMaximumCumulativeCostInstance :=
  ([(0, 2)], [], (0, 0))

example : accept (bitEncode ternary) = true := by decide

example : accept (bitEncode costTwo) = false := by decide

example : accept (bitEncode costMinusTwo) = false := by decide

example : accept [true] = false := by decide

example : restrict (bitEncode costTwo) = [] := by decide

end CSLibExtTest.Complexity.NPComplete.TernaryCostsMemNP
