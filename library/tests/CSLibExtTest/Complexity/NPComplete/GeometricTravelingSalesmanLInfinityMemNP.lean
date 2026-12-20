/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GeometricTravelingSalesmanLInfinityMemNP

/-!
# Tests of the L∞ traveling salesman verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesmanLInfinity

open MetaMathlibExt.BitstringEncoding

example : geometricTravelingSalesmanLInfinityDec ∈ Cslib.Complexity.NP :=
  geometricTravelingSalesmanLInfinity_mem_NP

private def runTour (P : Points) (B : ℕ) (C : List Visit) :=
  verify (bitEncode (P, B), bitEncode C)

-- The points are (-1, 0) and (1, 1). The return edge costs another two units.
private def twoPoints : Points := [((0, 1), (0, 0)), ((1, 0), (1, 0))]

example : runTour twoPoints 4 [(1, 0), (0, 2)] = true := by decide
example : runTour twoPoints 3 [(1, 0), (0, 2)] = false := by decide
example : runTour twoPoints 4 [(0, 0), (0, 2)] = false := by decide
example : runTour twoPoints 4 [(0, 0), (2, 2)] = false := by decide

-- Two encodings of (0, 0) do not give distinct points.
example : runTour [((0, 0), (0, 0)), ((1, 1), (0, 0))] 2 [(0, 0), (1, 1)] = false := by
  decide

-- A singleton can wait until the deadline, which must be positive.
example : runTour [((0, 0), (0, 0))] 1 [(0, 0)] = true := by decide
example : runTour [((0, 0), (0, 0))] 0 [(0, 0)] = false := by decide
example : runTour [] 1 [] = false := by decide
example : verify ([true], []) = false := by decide
example : verify (bitEncode (twoPoints, 4), [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesmanLInfinity
