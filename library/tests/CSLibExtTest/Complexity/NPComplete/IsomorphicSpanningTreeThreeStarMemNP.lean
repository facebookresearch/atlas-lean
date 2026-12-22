/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStarMemNP

/-!
# Tests for the 3-star verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.IsomorphicSpanningTreeThreeStarMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTree
open MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStar

-- The host is a cycle. Its spanning path and the relabelled target use different roots.
private def cycle : IsomorphicSpanningTreeInstance :=
  (4, [(0, 1), (2, 1), (2, 3), (3, 0)], 4, [(2, 0), (3, 1), (2, 3)])

private def witness : Certificate :=
  ([0, 1, 2, 3], (0, [(1, 2, 3)]), (1, [(3, 2, 0)]))

example : verify (bitEncode cycle, bitEncode witness) = true := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
    checkRaw_eq (bitDecode_bitEncode cycle) (bitDecode_bitEncode witness)]
  decide

-- A walk with a repeated vertex has the right edges and size but does not span.
example : check cycle ([0, 1, 2, 3], (0, [(1, 2, 1)]), witness.2.2) = false := by decide

-- Repeating a vertex in the purported range cannot hide the missing vertex.
example : check cycle ([0, 1, 2, 2], (0, [(1, 2, 1)]), witness.2.2) = false := by decide

-- Distinct legs can be given in any order.
example : check (7, threeStarEdges 2, 7, threeStarEdges 2)
    (List.range 7, (0, [(4, 5, 6), (1, 2, 3)]), (0, [(1, 2, 3), (4, 5, 6)])) = true := by
  decide

-- A fourth edge in the target is forbidden even when all three required edges occur.
example : check (4, cycle.2.1, 4, (1, 0) :: cycle.2.2.2) witness = false := by decide

-- The same host edge in both orientations is malformed.
example : check (4, (1, 0) :: cycle.2.1, 4, cycle.2.2.2) witness = false := by decide

-- A one-vertex tree has no legs.
example : check (1, [], 1, []) ([0], (0, []), (0, [])) = true := by decide

example : verify ([true], bitEncode witness) = false := by decide
example : verify (bitEncode cycle, [true]) = false := by decide

example : isomorphicSpanningTreeThreeStarDec ∈ Cslib.Complexity.NP :=
  isomorphicSpanningTreeThreeStar_mem_NP

end CSLibExtTest.Complexity.NPComplete.IsomorphicSpanningTreeThreeStarMemNP
