/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminalsMemNP

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminals

example : directedTwoCommodityIntegralFlowCommonTerminalsDec ∈ Cslib.Complexity.NP :=
  directedTwoCommodityIntegralFlowCommonTerminals_mem_NP

-- Commodity one goes through an intermediate vertex; commodity two travels directly.
-- The remaining vertices are isolated.
private def network (k : ℕ) : Instance :=
  ((2 ^ 50, [(0, 1, 3), (1, 2, 3), (0, 2, 5)], (0, 2, 3), (0, 2, 5)), [(0, 1, k)])

private def route (a : ℕ) : List Entry :=
  [((0, 1, 3), a, 0), ((1, 2, 3), 3, 0), ((0, 2, 5), 0, 5)]

-- Contributions at the intermediate vertex and the sink, in arc order.
example : (route 3).map (incoming flow₁ 1) = [3, 0, 0] ∧
    (route 3).map (outgoing flow₁ 1) = [0, 3, 0] := by decide

example : (route 3).map (incoming flow₂ 2) = [0, 0, 5] ∧
    (route 3).map (outgoing flow₂ 2) = [0, 0, 0] := by decide

example : check (network 1) (route 3) := by decide

-- Change only the permitted commodity, then only the inflow to vertex 1.
example : ¬check (network 2) (route 3) := by decide
example : ¬check (network 1) (route 2) := by decide

-- Each flow fits separately, but they must share the capacity.
example : ¬check ((2, [(0, 1, 1)], (0, 1, 1), (0, 1, 1)), [])
    [((0, 1, 1), 1, 1)] := by decide

-- Multiplicity is checked by endpoints, not by the entire triple.
example : ¬check ((2, [(0, 1, 1), (0, 1, 2)], (0, 1, 1), (0, 1, 1)), [])
    [((0, 1, 1), 1, 0), ((0, 1, 2), 0, 1)] := by decide

example : ¬check ((network 1).1, [(0, 1, 1), (0, 1, 1)]) (route 3) := by decide

-- The framed binary payload [false] decodes as two, not zero.
open MetaMathlibExt.BitstringEncoding in
example : (bitDecode (α := List ℕ) [true, false, false]).map bitEncode =
    some [true, false, true, true, false] := by decide

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminals
