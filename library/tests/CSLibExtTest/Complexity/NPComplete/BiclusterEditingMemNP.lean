/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BiclusterEditingMemNP

/-!
# BICLUSTER EDITING verifier tests

Test the rectangle condition, the budget, invalid edits and noncanonical duplicate edges.
-/

namespace CSLibExtTest.Complexity.NPComplete.BiclusterEditingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BiclusterEditing

example : biclusterEditingDec ∈ Cslib.Complexity.NP := biclusterEditing_mem_NP

private def path (k : ℕ) : BiclusterEditingInstance := (2, 2, [(0, 0), (1, 0), (1, 1)], k)

-- The missing corner breaks the rectangle. Adding it or deleting the middle edge repairs it.
example : verify (bitEncode (path 1), []) = false := by decide

example : verify (bitEncode (path 1), bitEncode ([(0, 1)] : List (ℕ × ℕ))) = true := by decide

example : verify (bitEncode (path 1), bitEncode ([(1, 0)] : List (ℕ × ℕ))) = true := by decide

example : verify (bitEncode (path 0), bitEncode ([(0, 1)] : List (ℕ × ℕ))) = false := by decide

-- A zero-size side allows no edit, even with budget to spare.
example : verify (bitEncode ((0, 1, [], 1) : BiclusterEditingInstance), []) = true := by decide

example : verify (bitEncode ((0, 1, [], 1) : BiclusterEditingInstance),
    bitEncode ([(0, 0)] : List (ℕ × ℕ))) = false := by decide

-- The two different first-coordinate payloads both mean 2.
example : distinctEdges (delimit (delimit [false]) ++ delimit (delimit [false, true])) = false := by
  decide

example : verify ([true], []) = false := by decide

example : verify (bitEncode (path 1), [true]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.BiclusterEditingMemNP
