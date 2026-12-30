/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoDirRecognitionMemNP

/-! # Checks for the 2-DIR recognition verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoDirRecognition

open BitstringEncoding

example : twoDirRecognitionDec ∈ Cslib.Complexity.NP := twoDirRecognition_mem_NP

-- The representation uses signed differences, not truncated subtraction of naturals.
example : toPoint ((1, 3), (5, 2)) = ((-2 : ℝ), (3 : ℝ)) := by
  norm_num [toPoint, Prod.map, GeometricTravelingSalesman.point, GeometricTravelingSalesman.toInt]

example (s : Seg) : segPoints s = SimpleGraph.Segment (toPoint s.1) (toPoint s.2) := rfl

private def input (n : ℕ) (es : Edges) := bitEncode ((n, es) : TwoDirRecognitionInstance)

private def edge := input 2 [(0, 1)]
private def left := delimit (pack 0 ((0, 1), (0, 0)))
private def corner := left ++ delimit (pack 1 ((1, 1), (0, 1)))

-- Closed segments can meet at a shared endpoint, overlap or coincide.
example : verify (edge, corner) = true := by decide
example : verify (input 2 [(1, 0)], left ++ delimit (pack 1 ((0, 2), (0, 0)))) = true := by
  decide
example : verify (edge, left ++ delimit (pack 1 ((0, 1), (0, 0)))) = true := by decide

-- The same contact must be rejected on a nonedge, and a listed edge cannot be missed.
example : verify (input 2 [], corner) = false := by decide
example : verify (edge, left ++ delimit (pack 1 ((0, 1), (1, 1)))) = false := by decide
example : verify (edge, left) = false := by decide

-- A point and a box of positive area both fail the axis segment test.
example : verify (edge, left ++ delimit (pack 1 ((0, 0), (0, 0)))) = false := by decide
example : verify (edge, left ++ delimit (pack 1 ((0, 1), (0, 1)))) = false := by decide

-- Isolated vertices need no records, even with a large binary vertex count.
example : verify (input 0 [], []) = true := by decide
example : verify (input 65536 [(0, 1)], corner) = true := by decide

-- The payload [false] decodes to two, both for matching and for detecting duplicates
-- against the canonical encoding [false, true].
private def rawEdge := delimit (delimit [false] ++ [true])
private def upper := delimit (pack 2 ((0, 1), (0, 0))) ++ delimit (pack 1 ((1, 1), (0, 1)))

example : verify (delimit [true, true] ++ rawEdge, upper) = true := by decide
example : verify (input 3 [(2, 1)] ++ rawEdge, upper) = false := by decide

-- Malformed graphs, truncated input and a truncated row frame.
example : verify (input 2 [(0, 1), (1, 0)], corner) = false := by decide
example : verify (input 2 [(0, 1), (0, 1)], corner) = false := by decide
example : verify (input 1 [(0, 1)], corner) = false := by decide
example : verify (input 1 [(0, 0)], left) = false := by decide
example : verify ([true], []) = false := by decide
example : verify (input 0 [], [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoDirRecognition
