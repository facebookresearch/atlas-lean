/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HornCoreMemNP

/-!
# HORN CORE membership tests

Check the Horn representation criterion and the framed verifier, including zero variables,
reordered rows, noncanonical binary naturals and malformed input.
-/

namespace CSLibExtTest.Complexity.NPComplete.HornCoreMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HornCore

example : hornCoreDec ∈ Cslib.Complexity.NP := hornCore_mem_NP

private abbrev rows : List (List Bool) := [[true, false], [false, true], [false, false]]

-- The two incomparable rows require their meet; adding it suffices.
example : ¬∃ φ, IsHornModelSet 2 (rows.take 2) φ := by
  rw [exists_isHornModelSet_iff (by decide)]
  decide

example : ∃ φ, IsHornModelSet 2 rows φ := by
  rw [exists_isHornModelSet_iff (by decide)]
  decide

-- The certificate need not follow input order. The noncanonical code `[false]` denotes 2.
example : verify (delimit [false] ++ bitEncode (rows, (3 : ℕ)), bitEncode rows.reverse) = true := by
  have hx : bitDecode (α := HornCoreInstance) (delimit [false] ++ bitEncode (rows, (3 : ℕ))) =
      some (2, rows, 3) := by decide +kernel
  rw [verify_iff hx (bitDecode_bitEncode _), exists_isHornModelSet_iff (by decide)]
  simp only [WellFormed, List.subset_def]
  decide

example : verify (bitEncode ((2, rows, 2) : HornCoreInstance),
    bitEncode (rows.take 2)) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _),
    exists_isHornModelSet_iff (by decide)]
  simp only [WellFormed, List.subset_def]
  decide

-- Even a closed family of the right size must be a subset of the input.
example : verify (bitEncode ((2, rows, 1) : HornCoreInstance),
    bitEncode [[true, true]]) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _),
    exists_isHornModelSet_iff (by decide)]
  simp only [WellFormed, List.subset_def]
  decide

-- A repeated row cannot inflate the size of the candidate.
example : verify (bitEncode ((2, rows, 2) : HornCoreInstance),
    bitEncode [[false, false], [false, false]]) = false := by
  decide +kernel

-- There is one empty assignment, but the lower bound must still be positive.
example : verify (bitEncode ((0, [[]], 1) : HornCoreInstance),
    bitEncode ([[]] : List (List Bool))) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _),
    exists_isHornModelSet_iff (by decide)]
  simp only [WellFormed, List.subset_def]
  decide

example : verify (bitEncode ((0, [[]], 0) : HornCoreInstance), []) = false := by
  decide +kernel

-- A truncated frame on either side must fail, as must a row of the wrong width.
example (w : List Bool) : verify ([true], w) = false := by
  have h : bitDecode (α := HornCoreInstance) [true] = none := rfl
  simp [verify, h]

example (x : List Bool) : verify (x, [true]) = false := by
  have h : bitDecode (α := List (List Bool)) [true] = none := rfl
  simp [verify, h]

example : verify (bitEncode ((1, rows, 3) : HornCoreInstance), bitEncode rows) = false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.HornCoreMemNP
