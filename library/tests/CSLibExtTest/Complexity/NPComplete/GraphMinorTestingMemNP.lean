/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GraphMinorTestingMemNP

/-!
# Tests for sparse GRAPH MINOR TESTING certificates
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphMinorTestingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphMinorTesting

example : graphMinorTestingDec ∈ Cslib.Complexity.NP := graphMinorTesting_mem_NP

-- Contract `0 - 1` in a square, keeping a fifth, isolated vertex. Slot 3 is reserved for
-- that vertex even though the table contains no row for it.
private abbrev square := [(0, 1), (1, 2), (2, 3), (3, 0)]
private abbrev triangle := [(0, 1), (1, 2), (2, 0)]
private abbrev rows := [(0, 0, 0, 0), (1, 4, 0, 1), (2, 1, 1, 0), (3, 2, 2, 0)]

private theorem contraction : Table 5 square 4 triangle rows := by
  unfold Table Linked
  decide

example : graphMinorTestingDec
    (bitEncode ((5, square, 4, triangle) : GraphMinorTestingInstance)) = true := by
  simp only [graphMinorTestingDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, table_sound contraction⟩

-- A non-root cannot take the slot of an unlisted branch.
example : ¬ Table 5 square 4 triangle
    [(0, 0, 0, 0), (1, 3, 0, 1), (2, 1, 1, 0), (3, 2, 2, 0)] := by
  unfold Table Linked
  decide

-- The same vertex cannot serve two roots, and a non-root must decrease its depth.
example : ¬ Table 2 [] 2 [] [(0, 0, 0, 0), (0, 1, 1, 0)] := by
  unfold Table Linked
  decide

example : ¬ Table 2 [(0, 1)] 1 [] [(0, 0, 0, 0), (1, 1, 0, 0)] := by
  unfold Table Linked
  decide

-- With no edges the table can be empty, regardless of the binary vertex counts.
example (k n : ℕ) (h : k ≤ n) : GraphMinorTestingFeasible (n, [], k, []) :=
  table_sound (C := []) (by simp [Table, h])

example (n : ℕ) : ¬ Table n [] (n + 1) [] [] := by simp [Table]

-- Decoding is mandatory, independent of the check on successful decodes.
example (g : List Bool → Bool) (w : List Bool) : verify g ([true], w) = false := rfl

end CSLibExtTest.Complexity.NPComplete.GraphMinorTestingMemNP
