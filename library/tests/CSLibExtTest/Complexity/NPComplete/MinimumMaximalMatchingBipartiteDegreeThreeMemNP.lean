/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThreeMemNP

/-!
# Tests for the subcubic bipartite matching verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThree

example : minimumMaximalMatchingBipartiteDegreeThreeDec ∈ Cslib.Complexity.NP :=
  minimumMaximalMatchingBipartiteDegreeThree_mem_NP

-- A star with mixed orientations is allowed at degree three but not four.
example : subcubic [(1, 0), (0, 2), (3, 0)] = true := by decide
example : subcubic [(1, 0), (0, 2), (3, 0), (0, 4)] = false := by decide

-- On a path of three edges the middle edge dominates, but the first does not.
example : dominates [(0, 1), (1, 2), (2, 3)] [1] = true := by decide
example : dominates [(0, 1), (1, 2), (2, 3)] [0] = false := by decide
example : dominates [(0, 1)] [1] = false := by decide

private def oneEdge (k : ℕ) := bitEncode ((2, [(0, 1)], k) : ℕ × List (ℕ × ℕ) × ℕ)

private def witness (c : ℕ) :=
  delimit (bitEncode ([0] : List ℕ)) ++ bitEncode ([(0, c)] : List (ℕ × ℕ))

example : verify (oneEdge 1, witness 1) = true := by decide
example : verify (oneEdge 1, witness 0) = false := by decide
example : verify (oneEdge 0, witness 1) = false := by decide
example : verify (oneEdge 2, witness 1) = false := by decide
example : verify ([], witness 1) = false := by decide

end CSLibExtTest.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThreeMemNP
