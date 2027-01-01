/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaxBisectionUnitDiskMemNP

/-!
# MAXIMUM BISECTION on unit disk graphs: verifier tests

The check runs on decoded instances and certificates. A rational code `((a, b), d)` with
positive denominator stands for `(a - b) / d`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaxBisectionUnitDiskMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode)
open MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs (MaxCutUnitDiskGraphsInstance)
open MetaMathlibExt.Complexity.NPComplete.MaxBisectionUnitDisk

example : maxBisectionUnitDiskDec ∈ Cslib.Complexity.NP :=
  maxBisectionUnitDisk_mem_NP

-- The centre with nonnegative integer coordinates `(x, y)`.
private def pt (x y : ℕ) : RatCode × RatCode := (((x, 0), 1), ((y, 0), 1))

-- The unit square: its sides are the edges, its diagonals (length `√2`) are not.
private def square : List (RatCode × RatCode) := [pt 0 0, pt 1 0, pt 1 1, pt 0 1]

private def sides : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (0, 3)]

-- Opposite corners on one side cut all four edges; no certificate shows five.
example : check ((square, sides, 4), (2, [0, 2], [0, 1, 2, 3], [0, 1, 2, 3])) = true := by
  decide

example : check ((square, sides, 5), (2, [0, 2], [0, 1, 2, 3], [0, 1, 2, 3])) = false := by
  decide

-- The same square with a side missing, or with a diagonal added, is not its unit disk graph.
example : check ((square, [(0, 1), (1, 2), (2, 3)], 3),
    (2, [0, 2], [0, 1, 2], [0, 1, 2, 3])) = false := by decide

example : check ((square, sides ++ [(0, 2)], 4),
    (2, [0, 2], [0, 1, 2, 3], [0, 1, 2, 3])) = false := by decide

-- `(0, 0)` and `(3/5, 4/5)` are at distance exactly `1`, so they must be joined.
private def touching : List (RatCode × RatCode) :=
  [pt 0 0, (((3, 0), 5), ((4, 0), 5)), pt 10 0, pt 11 0]

example : check ((touching, [(0, 1), (2, 3)], 1), (2, [0, 2], [1], [0, 1, 2, 3])) = true := by
  decide

example : check ((touching, [(2, 3)], 1), (2, [0, 2], [0], [0, 1, 2, 3])) = false := by decide

-- Three vertices: a side of one vertex.
example : check (([pt 0 0, pt 1 0, pt 2 0], [(0, 1), (1, 2)], 2),
    (1, [1], [0, 1], [0, 1, 2])) = true := by decide

-- A side of the wrong size, a cut position whose edge does not cross, a vertex list with a
-- repeated or a missing vertex, and a cut list with a repeated or an out-of-range position fail.
example : check ((square, sides, 2), (1, [0], [0, 3], [0, 1, 2, 3])) = false := by decide

example : check ((square, sides, 2), (2, [0, 1], [0, 1], [0, 1, 2, 3])) = false := by decide

example : check ((square, sides, 4), (2, [0, 2], [0, 1, 2, 3], [0, 1, 2, 2])) = false := by
  decide

example : check ((square, sides, 4), (2, [0, 2], [0, 1, 2, 3], [0, 1, 2])) = false := by decide

example : check ((square, sides, 4), (2, [0, 2], [0, 1, 2, 2], [0, 1, 2, 3])) = false := by
  decide

example : check ((square, sides, 4), (2, [0, 2], [0, 1, 2, 4], [0, 1, 2, 3])) = false := by
  decide

-- Malformed instances: `1/1` and `2/2` are the same centre, and a zero denominator.
example : check (([(((1, 0), 1), ((0, 0), 1)), (((2, 0), 2), ((0, 0), 1))], [(0, 1)], 1),
    (1, [0], [0], [0, 1])) = false := by decide

example : check (([(((0, 0), 0), ((0, 0), 1)), pt 1 0], [(0, 1)], 1),
    (1, [0], [0], [0, 1])) = false := by decide

-- Coordinates and bounds in binary: centres a billion units out, and a bound of a billion.
example : check (([pt 1000000000 0, pt 1000000001 0], [(0, 1)], 1),
    (1, [0], [0], [0, 1])) = true := by decide

example : check ((square, sides, 1000000000),
    (2, [0, 2], [0, 1, 2, 3], [0, 1, 2, 3])) = false := by decide

-- An undecodable string is a no-instance.
example : maxBisectionUnitDiskDec [true] = false := by
  have h : bitDecode (α := MaxCutUnitDiskGraphsInstance) [true] = none := by decide
  simp [maxBisectionUnitDiskDec, h]

end CSLibExtTest.Complexity.NPComplete.MaxBisectionUnitDiskMemNP
