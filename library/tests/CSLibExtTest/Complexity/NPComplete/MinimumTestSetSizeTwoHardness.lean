/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumTestSetSizeTwoHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to MINIMUM TEST SET with tests of size at most 2 -/

namespace CSLibExtTest.Complexity.NPComplete.MinimumTestSetSizeTwoHardness

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete MinimumTestSetSizeTwo

-- A truncated encoding, a repeated element, a list of two, an element outside the universe,
-- and fewer sets than a cover needs.
example : reduce [true] = bitEncode ((0, [], 0) : MinimumTestSet.MinimumTestSetInstance) := by
  decide
example : convert (1, [[0, 1, 1]]) = (0, [], 0) := by decide
example : convert (1, [[0, 1]]) = (0, [], 0) := by decide
example : convert (1, [[0, 1, 3]]) = (0, [], 0) := by decide
example : convert (2, [[0, 1, 2]]) = (0, [], 0) := by decide

-- No elements need no sets.
example : convert (0, []) = (0, [[]], 1) := by decide

-- Elements 0, 1 and 2 have leaves 3, 4 and 5. The set has the path 6, 7, 8, and 9 is isolated.
example : convert (1, [[2, 0, 1]]) =
    (10, [[0, 3], [1, 4], [2, 5], [2, 6], [0, 7], [1, 8], [6, 7], [7, 8]], 6) := by decide

private noncomputable def answer (q : ℕ) (C : List (List ℕ)) : Bool :=
  minimumTestSetSizeTwoDec (reduce (bitEncode (q, C)))

private theorem answer_iff (q : ℕ) (C : List (List ℕ)) :
    answer q C = true ↔
      ExactCoverBy3Sets.WellFormed (q, C) ∧ ExactCoverBy3Sets.ExactCoverBy3SetsFeasible (q, C) := by
  simp [answer, ← reduce_correct, ExactCoverBy3Sets.exactCoverBy3SetsDec]

-- The first and last sets partition the six elements.
example : answer 2 [[0, 1, 2], [2, 3, 4], [5, 4, 3]] = true := by
  have hw : ExactCoverBy3Sets.WellFormed (2, [(0, 1, 2), (2, 3, 4), (5, 4, 3)].map row) := by
    unfold ExactCoverBy3Sets.WellFormed
    decide
  exact (answer_iff _ _).mpr ⟨hw, (exactCover_iff hw).mpr ⟨{0, 2}, by decide, by
    unfold Covers
    decide⟩⟩

-- Every two of these sets overlap.
example : answer 2 [[0, 1, 2], [2, 3, 4], [1, 4, 5]] = false := by
  rw [Bool.eq_false_iff, ne_eq, answer_iff]
  rintro ⟨hw, h⟩
  have := (exactCover_iff (ts := [(0, 1, 2), (2, 3, 4), (1, 4, 5)]) hw).mp h
  unfold Covers at this
  revert this
  decide

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    minimumTestSetSizeTwoDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minimumTestSetSizeTwo
  exact ⟨f, hf, (h _).symm.trans
    (Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide))⟩

end CSLibExtTest.Complexity.NPComplete.MinimumTestSetSizeTwoHardness
