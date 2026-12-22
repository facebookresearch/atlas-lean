/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GridIntersectionGraphRecognition

/-! # Checks for the sparse grid drawing verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.GridIntersectionGraphRecognition

open BitstringEncoding

example : gridIntersectionGraphRecognitionDec ∈ Cslib.Complexity.NP :=
  gridIntersectionGraphRecognition_mem_NP

-- An empty drawing needs no rows, regardless of how many vertices are isolated.
example : verify (bitEncode ((1024, 1024, []) : Instance), []) = true := by decide

-- A point on each side is a valid representation of a single edge.
private def point := row (0, 0) (0, 0, 0) (0, 0, 0)

example : verify (bitEncode ((2, 3, [(0, 0)]) : Instance), delimit point) = true := by decide

-- A second point at the same location violates disjointness within each side.
example : verify (bitEncode ((2, 2, [(0, 0), (1, 1)]) : Instance),
    delimit point ++ delimit (row (1, 1) (0, 0, 0) (0, 0, 0))) = false := by decide

-- The input may use a noncanonical payload for the first endpoint (two).
example : verify (delimit [true, true] ++ (delimit [true] ++ delimit (delimit [false])),
    delimit (row (2, 0) (0, 0, 0) (0, 0, 0))) = true := by decide

-- Parallel segments are disjoint, but there are two unlisted crossings.
example : verify (bitEncode ((2, 2, [(0, 0), (1, 1)]) : Instance),
    delimit (row (0, 0) (0, 0, 1) (0, 0, 1)) ++
      delimit (row (1, 1) (1, 0, 1) (1, 0, 1))) = false := by decide

-- Distinct rows for the same edge cannot get around duplicate detection.
example : verify (bitEncode ((1, 1, [(0, 0), (0, 0)]) : Instance),
    delimit point ++ delimit (row (0, 0) (0, 0, 1) (0, 0, 1))) = false := by decide

-- Reject a truncated certificate, and an input with an out-of-range endpoint.
example : verify (bitEncode ((1, 1, [(0, 0)]) : Instance), [true]) = false := by decide
example : verify (bitEncode ((0, 1, [(0, 0)]) : Instance), delimit point) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.GridIntersectionGraphRecognition
