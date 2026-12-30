/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementUnitDiskGraphsMemNP

/-!
# MINIMUM CUT LINEAR ARRANGEMENT on unit disk graphs: reduction tests

* Centers at distance exactly `1`, along an axis, along a diagonal and with binary coordinates
  near `2 ^ 40`, need their edge; centers farther apart must not have one.
* Equal centers, as the same code or as two codes of one value, a zero denominator and an
  undecodable string are sent to the instance `(0, [], 0)`.
* An entry out of range, or a loop, is not an edge of the graph: such an instance is kept as
  `(|P|, E, 1)`, which the target problem rejects.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumCutLinearArrangementUnitDiskGraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode)
open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
  (MinimumCutLinearArrangementInstance)
open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementUnitDiskGraphs

-- The center `(a / d, b / d)` with nonnegative coordinates.
private def pt (a b d : ℕ) : RatCode × RatCode := (((a, 0), d), ((b, 0), d))

-- The raw instance with centers `P`, edge list `E` and bound `1`.
private def raw (P : List (RatCode × RatCode)) (E : List (ℕ × ℕ)) : List Bool :=
  bitEncode ((P, E, 1) : MinimumCutLinearArrangementUnitDiskGraphsInstance)

-- The instance the reduction keeps, and the fixed instance for everything else.
private def kept (n : ℕ) (E : List (ℕ × ℕ)) : List Bool :=
  bitEncode ((n, E, 1) : MinimumCutLinearArrangementInstance)
private def no : List Bool := bitEncode ((0, [], 0) : MinimumCutLinearArrangementInstance)

-- Distance exactly `1` along an axis: the edge is needed.
example : reduce (raw [pt 0 0 1, pt 1 0 1] [(0, 1)]) = kept 2 [(0, 1)] := by decide +kernel
example : reduce (raw [pt 0 0 1, pt 1 0 1] [(1, 0)]) = kept 2 [(1, 0)] := by decide +kernel
example : reduce (raw [pt 0 0 1, pt 1 0 1] []) = no := by decide +kernel

-- A negative coordinate: `(-1, 0)` and `(0, 0)` are at distance `1`.
example : reduce (raw [(((0, 1), 1), ((0, 0), 1)), pt 0 0 1] [(0, 1)]) = kept 2 [(0, 1)] := by
  decide +kernel
example : reduce (raw [(((0, 1), 1), ((0, 0), 1)), pt 0 0 1] []) = no := by decide +kernel

-- Distance exactly `1` along a diagonal, from `(0, 0)` to `(3 / 5, 4 / 5)`.
example : reduce (raw [pt 0 0 1, pt 3 4 5] [(0, 1)]) = kept 2 [(0, 1)] := by decide +kernel
example : reduce (raw [pt 0 0 1, pt 3 4 5] []) = no := by decide +kernel

-- Distance `2`: no edge allowed.
example : reduce (raw [pt 0 0 1, pt 2 0 1] []) = kept 2 [] := by decide +kernel
example : reduce (raw [pt 0 0 1, pt 2 0 1] [(0, 1)]) = no := by decide +kernel

-- Binary coordinates: `2 ^ 40 / 2 ^ 40 = 1` is at distance `1` from the origin, and
-- `(2 ^ 40 + 1) / 2 ^ 40` just beyond it.
example : reduce (raw [pt (2 ^ 40) 0 (2 ^ 40), pt 0 0 1] [(0, 1)]) = kept 2 [(0, 1)] := by
  decide +kernel
example : reduce (raw [pt (2 ^ 40) 0 (2 ^ 40), pt 0 0 1] []) = no := by decide +kernel
example : reduce (raw [pt (2 ^ 40 + 1) 0 (2 ^ 40), pt 0 0 1] []) = kept 2 [] := by decide +kernel
example : reduce (raw [pt (2 ^ 40 + 1) 0 (2 ^ 40), pt 0 0 1] [(0, 1)]) = no := by decide +kernel

-- Equal centers, as the same code and as `0 / 1` and `(1 - 1) / 1`.
example : reduce (raw [pt 0 0 1, pt 0 0 1] [(0, 1)]) = no := by decide +kernel
example : reduce (raw [pt 0 0 1, (((1, 1), 1), ((0, 0), 1))] [(0, 1)]) = no := by decide +kernel

-- A zero denominator, and a string that is not an instance.
example : reduce (raw [(((0, 0), 0), ((0, 0), 1))] []) = no := by decide +kernel
example : reduce [true] = no := by decide +kernel

-- An entry out of range and a loop pass the test.
example : reduce (raw [pt 0 0 1] [(0, 5)]) = kept 1 [(0, 5)] := by decide +kernel
example : reduce (raw [pt 0 0 1] [(0, 0)]) = kept 1 [(0, 0)] := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.MinimumCutLinearArrangementUnitDiskGraphsMemNP
