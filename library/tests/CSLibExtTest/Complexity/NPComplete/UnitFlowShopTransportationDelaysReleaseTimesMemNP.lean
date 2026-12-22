/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesMemNP

/-! # Tests for the unit flow shop verifier with delays and release dates -/

namespace CSLibExtTest.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimes

example : unitFlowShopTransportationDelaysReleaseTimesDec ∈ Cslib.Complexity.NP :=
  unitFlowShopTransportationDelaysReleaseTimes_mem_NP

private def runCheck (i : Input) (rows : List Row) := verify (bitEncode i, bitEncode rows)

example : runCheck ([], 0) [] = true := by decide
example : verify ([], []) = false := by decide
example : verify (bitEncode (([], 0) : Input), [false]) = false := by decide

-- Identical jobs with distinct starts. They finish at 5 and 6, exactly meeting the bound.
private def jobs : List (ℕ × ℕ) := [(1, 2), (1, 2)]
private def rows : List Row := [(1, 4, 4, 5), (2, 5, 5, 11)]

example : runCheck (jobs, 11) rows = true := by decide
example : runCheck (jobs, 10) rows = false := by decide
example : runCheck (jobs, 11) [(1, 4, 4, 5)] = false := by decide
-- A forged total cannot make the second job look like the first one.
example : runCheck (jobs, 11) [(1, 4, 4, 5), (1, 4, 4, 5)] = false := by decide
-- Conflicts on the first and second machines respectively, with correct running totals.
example : runCheck (jobs, 11) [(1, 4, 4, 5), (1, 5, 4, 11)] = false := by decide
example : runCheck (jobs, 12) [(1, 5, 4, 6), (2, 5, 5, 12)] = false := by decide
-- Starting too early on the first machine, then on the second.
example : runCheck ([(1, 2)], 4) [(0, 3, 3, 4)] = false := by decide
example : runCheck ([(1, 2)], 4) [(1, 3, 4, 4)] = false := by decide

end CSLibExtTest.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesMemNP
