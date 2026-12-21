/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimesMemNP

/-! # Tests for the unit open-shop verifier with release dates and delays -/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes

open MetaMathlibExt.BitstringEncoding

example : unitOpenShopTransportationDelaysReleaseTimesDec ∈ Cslib.Complexity.NP :=
  unitOpenShopTransportationDelaysReleaseTimes_mem_NP

-- Both jobs have the same data. They start on opposite machines at release time 1,
-- swap after one unit of transport, and each completes at time 4.
private def schedule : List Row := [((0, 4), (1, 3), 3), ((4, 8), (3, 1), 3)]

example : verify (bitEncode (([(1, 1), (1, 1)], 8) : Instance), bitEncode schedule) = true := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
    raw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : check ([(1, 1), (1, 1)], 7) schedule = false := by decide
example : check ([(2, 1), (1, 1)], 8) schedule = false := by decide
example : check ([(1, 1), (1, 2)], 8) schedule = false := by decide
example : check ([(1, 1)], 8) schedule = false := by decide

-- Each charge is correct, but the second row tries to reuse the first incoming total.
example : check ([(1, 1), (1, 1)], 8)
    [((0, 4), (1, 3), 3), ((0, 4), (3, 1), 3)] = false := by decide

-- Only machine 0 has a conflict.
example : check ([(1, 1), (1, 1)], 9)
    [((0, 4), (1, 3), 3), ((4, 9), (1, 4), 3)] = false := by decide

example : check ([], 0) [] = true := by decide
example : verify ([true], []) = false := by decide
example : verify (bitEncode (([], 0) : Instance), [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes
