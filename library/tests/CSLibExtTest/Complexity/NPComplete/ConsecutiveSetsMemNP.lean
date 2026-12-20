/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ConsecutiveSetsMemNP

/-!
# Tests for the CONSECUTIVE SETS verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.ConsecutiveSetsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ConsecutiveSets

example : consecutiveSetsDec ∈ Cslib.Complexity.NP := consecutiveSets_mem_NP

-- Two overlapping blocks, one a nontrivial permutation, in a word shorter than their sum.
private abbrev overlap : Certificate :=
  ([0, 1, 2], [([], [0, 1], [2]), ([0], [1, 2], [])])

example : verify (bitEncode ((3, [[1, 0], [1, 2]], 3) : ConsecutiveSetsInstance),
    bitEncode overlap) = true := by decide +kernel

-- An otherwise correct certificate cannot exceed the bound.
example : verify (bitEncode ((3, [[1, 0], [1, 2]], 2) : ConsecutiveSetsInstance),
    bitEncode overlap) = false := by decide +kernel

-- A proposed block that skips the middle letter does not reconstruct the word.
example : rowRaw (bitEncode [0, 1, 2]) (bitEncode [0, 2])
    (bitEncode (([], [0, 2], [1]) : Split)) = false := by decide +kernel

-- Two different codes of the same natural do not form a set of size two.
example : setRaw (delimit [false] ++ delimit [false, true]) (bitEncode [2, 2]) = false := by
  decide +kernel

-- The empty set has an empty block even over the empty alphabet.
example : verify (bitEncode ((0, [[]], 1) : ConsecutiveSetsInstance),
    bitEncode (([], [([], [], [])]) : Certificate)) = true := by decide +kernel

example : verify ([], bitEncode overlap) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.ConsecutiveSetsMemNP
