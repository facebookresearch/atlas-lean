/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeDimensionalStableMatchingMemNP

/-! # Tests for three-dimensional stable matching in NP -/

namespace CSLibExtTest.Complexity.NPComplete.ThreeDimensionalStableMatchingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalStableMatching

example : threeDimensionalStableMatchingDec ∈ Cslib.Complexity.NP :=
  threeDimensionalStableMatching_mem_NP

-- The empty matching needs neither an agent index nor a rank index.
example : verify (bitEncode ((0, [], [], []) : Instance),
    bitEncode ((0, [], [], [], []) : Certificate)) = true := by
  simp [verify, accepts, valid, rowsOk, partnerOk]

private abbrev one : Instance := (1, [[(0, 0)]], [[(0, 0)]], [[(0, 0)]])

example : verify (bitEncode one, bitEncode ((1, [0], [0], [0], [0]) : Certificate)) = true := by
  simp [verify, accepts, valid, one, rowsOk, rowOk, partnerOk, blocks, earlier]

-- Omitting an index cannot hide a blocking triple or a malformed ranking.
example : verify (bitEncode one, bitEncode ((1, [], [0], [0], [0]) : Certificate)) = false := by
  simp [verify, accepts, valid, one]

example : verify (bitEncode one, [true]) = false := by
  have h : bitDecode (α := Certificate) [true] = none := rfl
  simp [verify, h]

-- A duplicate pair fails even when the length and all the bounds are correct.
example : ¬ rowOk 2 4 [0, 1] [0, 1, 2, 3] [(0, 0), (0, 1), (1, 0), (0, 0)] := by
  intro h
  exact absurd (h.2.2.2 0 (by simp) 3 (by simp) rfl) (by decide)

-- For the identity matching, (0,1,1) blocks: the respective improvements in rank are
-- from 2 to 1 for the first agent, and from 1 to 0 for the other two.
private abbrev ranking : Row := [(0, 1), (1, 1), (0, 0), (1, 0)]

example : blocks (2, [ranking, ranking], [ranking, ranking], [ranking, ranking])
    [0, 1, 2, 3] [0, 1] [0, 1] 0 1 1 := by
  refine ⟨⟨1, by simp, 2, by simp, by decide, rfl, rfl⟩,
    ⟨0, by simp, 1, by simp, by decide, rfl, rfl⟩, ⟨0, by simp, 1, by simp, by decide, rfl, rfl⟩⟩

end CSLibExtTest.Complexity.NPComplete.ThreeDimensionalStableMatchingMemNP
