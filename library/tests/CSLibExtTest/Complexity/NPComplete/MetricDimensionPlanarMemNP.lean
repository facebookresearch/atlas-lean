/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MetricDimensionPlanarMemNP

/-!
# Tests for METRIC DIMENSION on planar graphs in NP

These examples cover the singleton, distances and resolving sets on a path, crossing edges,
disconnected graphs and malformed inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MetricDimensionPlanar

example : metricDimensionPlanarDec ∈ Cslib.Complexity.NP := metricDimensionPlanar_mem_NP

example : metricDimensionPlanarDec [] = false := rfl

example : verify ((1, [], 1), [(0, 0)], [[0]], []) = true := by decide
example : verify ((1, [], 0), [(0, 0)], [[0]], []) = false := by decide
example : verify ((2, [], 1), [(0, 0), (0, 1)], [[0, 1], [1, 0]], [0]) = false := by decide
example : verify ((2, [(0, 1), (1, 0)], 1), [(0, 0), (0, 1)], [[0, 1], [1, 0]], [0]) =
    false := by decide

private def path : MetricDimension.MetricDimensionInstance := (4, [(0, 1), (1, 2), (2, 3)], 1)
private def square : List Pixel := [(0, 0), (1, 0), (1, 1), (0, 1)]
private def lengths : List (List ℕ) := [[0, 1, 2, 3], [1, 0, 1, 2], [2, 1, 0, 1], [3, 2, 1, 0]]

example : verify (path, square, lengths, [0]) = true := by decide
example : distinguishes (path, square, lengths, [1]) = false := by decide
example : metricTest (path, square, [0, 1, 3, 4] :: lengths.tail, [0]) = false := by decide
example : metricTest (path, square, [0, 1, 2, 1] :: lengths.tail, [0]) = false := by decide
example : crossingsFree (path, [(0, 0), (1, 1), (1, 0), (0, 1)], lengths, [0]) = false := by
  decide

#print axioms metricDimensionPlanar_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MetricDimensionPlanar
