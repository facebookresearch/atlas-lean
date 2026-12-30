/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PathwidthMemNP

/-!
# Tests for sparse pathwidth certificates
-/

namespace CSLibExtTest.Complexity.NPComplete.PathwidthMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Pathwidth
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs (PathwidthChordalGraphsInstance)

-- A path uses two slots. Its endpoints may reuse one slot at disjoint times.
private def path : PathwidthChordalGraphsInstance := (3, [(0, 1), (1, 2)], 1)

private def rows : List Row := [(0, 0, 0, 1), (1, 1, 1, 2), (2, 0, 2, 2)]

example : verify (bitEncode path, bitEncode rows) = true := by decide

-- No row is needed for an isolated vertex, even with a large binary vertex count.
example : verify (bitEncode ((2 ^ 24, [], 1) : PathwidthChordalGraphsInstance), []) = true := by
  decide

-- Reject a slot collision, a missing endpoint, a gap across an edge and inconsistent intervals.
example : check path [(0, 0, 0, 1), (1, 0, 1, 2), (2, 1, 2, 2)] = false := by decide
example : check path rows.tail = false := by decide
example : check path [(0, 0, 0, 0), (1, 1, 1, 2), (2, 0, 2, 2)] = false := by decide
example : check path ((1, 1, 1, 1) :: rows) = false := by decide

-- A triangle can use three simultaneous slots only if the supplied bound permits slot 2.
private def triangle (k : ℕ) : PathwidthChordalGraphsInstance := (3, [(0, 1), (1, 2), (2, 0)], k)

private def cliqueRows : List Row := [(0, 0, 0, 0), (1, 1, 0, 0), (2, 2, 0, 0)]

example : verify (bitEncode (triangle 2), bitEncode cliqueRows) = true := by decide
example : verify (bitEncode (triangle 1), bitEncode cliqueRows) = false := by decide

-- A reversed duplicate is malformed even though the intervals cover both orientations.
example : verify (bitEncode ((3, [(0, 1), (1, 0)], 1) : PathwidthChordalGraphsInstance),
    bitEncode rows) = false := by decide
example : verify (bitEncode ((1, [], 0) : PathwidthChordalGraphsInstance), []) = false := by decide
example : verify ([], []) = false := by decide
example : verify (bitEncode path, [true]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.PathwidthMemNP
