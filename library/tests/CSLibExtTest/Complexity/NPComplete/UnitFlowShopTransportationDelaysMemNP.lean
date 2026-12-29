/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysMemNP

/-! # Tests for the unit flow shop verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays

open BitstringEncoding

example : unitFlowShopTransportationDelaysDec ∈ Cslib.Complexity.NP :=
  unitFlowShopTransportationDelays_mem_NP

-- No jobs need no time, but a truncated instance or certificate must fail.
example : verify (bitEncode (([], 0) : UnitFlowShopTransportationDelaysInstance), []) = true := by
  decide

example : verify ([true], []) = false := by decide

example : verify (bitEncode (([], 0) : UnitFlowShopTransportationDelaysInstance), [true]) =
    false := by decide

-- The noncanonical payload `[false]` decodes to two, both as a delay and as a start time.
example : verify (delimit (delimit [false]) ++ Computability.encodeNat 4,
    bitEncode ([(0, 2, 3)] : List (ℕ × ℕ × ℕ))) = true := by decide

-- Two different representations of time two still clash on the second machine.
example : verify (bitEncode (([0, 0], 3) : UnitFlowShopTransportationDelaysInstance),
    delimit (delimit [] ++ (delimit [] ++ [false])) ++
      delimit (bitEncode ((1, 1, 2) : ℕ × ℕ × ℕ))) = false := by decide

private def checkRows (ds : List ℕ) (k : ℕ) (rows : List (ℕ × ℕ × ℕ)) : Bool :=
  verify (bitEncode (ds, k), bitEncode rows)

-- Opposite orders on the machines, with the longer delay binding and no spare time.
example : checkRows [2, 0] 4 [(0, 2, 3), (1, 1, 2)] = true := by decide
example : checkRows [2, 0] 3 [(0, 2, 3), (1, 1, 2)] = false := by decide

-- The intermediate time cannot understate the delay, nor can machine two start at that time.
example : checkRows [2] 4 [(0, 1, 2)] = false := by decide
example : checkRows [2] 4 [(0, 2, 2)] = false := by decide

-- Missing, repeated and distinct but conflicting frames all fail.
example : checkRows [0, 0] 4 [(0, 0, 1)] = false := by decide
example : checkRows [0, 0] 4 [(0, 0, 1), (0, 0, 1)] = false := by decide
example : checkRows [0, 0] 4 [(0, 0, 1), (0, 0, 2)] = false := by decide
example : checkRows [0, 0] 4 [(0, 0, 2), (1, 1, 2)] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays
