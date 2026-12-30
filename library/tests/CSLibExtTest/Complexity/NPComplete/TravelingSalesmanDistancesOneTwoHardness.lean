/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TravelingSalesmanDistancesOneTwoHardness

namespace MetaMathlibExt.Complexity.NPComplete.TravelingSalesmanDistancesOneTwo

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    travelingSalesmanDistancesOneTwoDec :=
  satDec_polyManyOneRed_travelingSalesmanDistancesOneTwo

-- The input lists the first edge in reverse order.
example : Tsp.TspFeasible (toTsp (3, [(1, 0), (1, 2)])) :=
  ⟨[3, 0, 1, 2], by decide, by decide, by decide, by decide⟩

example : 4 < Tsp.TourLength (toTsp (3, [(1, 0), (1, 2)])).2.1 [3, 0, 2, 1] := by
  decide

-- A singleton path yields a two-city tour, with the return edge counted.
example : toTsp (1, []) = (2, [[0, 1], [1, 0]], 2) := by decide

-- An edge repeated in reverse is malformed. A large binary vertex count alone is not enough.
example : toTsp (2, [(0, 1), (1, 0)]) = (0, [], 0) := by decide
example : toTsp (2 ^ 64, []) = (0, [], 0) := by decide

end MetaMathlibExt.Complexity.NPComplete.TravelingSalesmanDistancesOneTwo
