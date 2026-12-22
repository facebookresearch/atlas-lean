/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsMemNP

/-!
# Tests for the fixed-length disjoint paths verifier

The examples run the verifier on framed inputs and certificates. They cover reversed edges,
empty interiors, overlapping paths, malformed inputs and noncanonical vertex numbers.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumFixedLengthDisjointPathsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths

example : maximumFixedLengthDisjointPathsDec ∈ Cslib.Complexity.NP :=
  maximumFixedLengthDisjointPaths_mem_NP

private def accepts (i : MaximumFixedLengthDisjointPathsInstance) (c : List (List ℕ)) : Bool :=
  verify (bitEncode i, bitEncode c)

-- The direct edge may be used once but not twice.
example : accepts (2, [(1, 0)], 0, 1, 1, 1) [[]] = true := by decide
example : accepts (2, [(1, 0)], 0, 1, 2, 1) [[], []] = false := by decide

-- A single path is not two paths, nor can it certify a different length.
example : accepts (2, [(0, 1)], 0, 1, 2, 1) [[]] = false := by decide
example : accepts (2, [(0, 1)], 0, 1, 1, 2) [[]] = false := by decide
example : accepts (2, [], 0, 1, 1, 1) [[]] = false := by decide

-- Two paths from 0 to 3 through different internal vertices.
example : accepts (4, [(1, 0), (1, 3), (0, 2), (3, 2)], 0, 3, 2, 2) [[1], [2]] = true := by
  decide

-- Distinct simple paths of the right length sharing the internal vertex 3.
set_option maxRecDepth 2048 in
example : accepts (5, [(0, 1), (1, 3), (0, 2), (2, 3), (3, 4)], 0, 4, 2, 3)
    [[1, 3], [2, 3]] = false := by decide

-- A walk returning to its source is not a path.
example : accepts (3, [(0, 1), (0, 2)], 0, 2, 1, 3) [[1, 0]] = false := by decide

example : verify ([], []) = false := by decide
example : accepts (2, [(0, 1), (1, 0)], 0, 1, 1, 1) [[]] = false := by decide

-- [false] and [false, true] both denote 2. A noncanonical endpoint is allowed, but
-- the two representations cannot disguise a repeated edge.
private def input (edges : List Bool) : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++ delimit edges ++ bitEncode ((0, 2, 1, 1) : ℕ × ℕ × ℕ × ℕ)

private def edge : List Bool := delimit (delimit [] ++ [false])

example : verify (input edge, bitEncode ([[]] : List (List ℕ))) = true := by decide
example : verify (input (edge ++ delimit (delimit [] ++ [false, true])),
    bitEncode ([[]] : List (List ℕ))) = false := by decide

end CSLibExtTest.Complexity.NPComplete.MaximumFixedLengthDisjointPathsMemNP
