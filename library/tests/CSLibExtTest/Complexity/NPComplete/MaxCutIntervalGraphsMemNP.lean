/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MaxCutIntervalGraphsMemNP

/-!
# Tests for MAX CUT on interval graphs
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutIntervalGraphs

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)

example : maxCutIntervalGraphsDec ∈ Cslib.Complexity.NP := maxCutIntervalGraphs_mem_NP

private def path : Edges := [(1, 0), (1, 2)]
private def colors : Edges := [(1, 0), (1, 0)]
private def rows : List Row := [(0, 0, 1), (1, 1, 2), (2, 2, 3)]
private def witness := bitEncode ((colors, path, colors, rows) : Certificate)

-- Run the complete bit-string verifier on a single edge and two point intervals.
example : verify (bitEncode ((2, [(0, 1)], 1) : MaxCutIntervalGraphsInstance),
    bitEncode (([(0, 1)], [(0, 1)], [(0, 1)], [(0, 0, 0), (1, 0, 0)]) : Certificate)) = true := by
  decide

-- Only the three nonisolated vertices need rows. Touching endpoints count as intersections.
example : verify (bitEncode ((2 ^ 64, path, 2) : MaxCutIntervalGraphsInstance), witness) =
    true := by
  unfold witness
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- A missing row, a missed edge and a spurious edge, respectively.
example : model path rows.tail = false := by decide
example : model path [(0, 0, 0), (1, 1, 2), (2, 2, 3)] = false := by decide
example : model path [(0, 0, 1), (1, 1, 2), (2, 1, 3)] = false := by decide

-- A bipartite selection still has to consist of input edges and reach the requested size.
example : accepts 3 path 1 colors [(0, 2)] [(0, 1)] rows = false := by decide
example : accepts 3 path 2 colors [(1, 0)] [(1, 0)] rows = false := by decide
example : accepts 3 path 0 colors [] [] rows = false := by decide

-- The triangle is an interval graph, but the three edges cannot all cross one cut.
example : accepts 3 [(0, 1), (1, 2), (2, 0)] 3 [(0, 1), (1, 2), (2, 0)]
    [(0, 1), (1, 2), (2, 0)] [(0, 1), (1, 0), (0, 1)] [(0, 0, 0), (1, 0, 0), (2, 0, 0)] =
    false := by decide

-- Even a duplicated edge with consistent colors is not a well-formed input.
example : accepts 3 [(1, 0), (1, 0)] 1 colors [(1, 0)] [(0, 1)] (rows.take 2) = false := by
  decide

-- Neither an undecodable instance nor an undecodable certificate can pass.
example : verify ([], witness) = false := by rfl
example : verify (bitEncode ((3, path, 2) : MaxCutIntervalGraphsInstance), []) = false := by
  simp [verify, show MetaMathlibExt.BitstringEncoding.bitDecode (α := Certificate) [] = none by rfl]

end MetaMathlibExt.Complexity.NPComplete.MaxCutIntervalGraphs
