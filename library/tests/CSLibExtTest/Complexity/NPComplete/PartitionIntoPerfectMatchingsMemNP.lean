/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsMemNP

/-!
# PARTITION INTO PERFECT MATCHINGS NP membership tests

The tests run the certificate check on two passing certificates for the four-cycle
`0 - 1 - 2 - 3 - 0` with at most two blocks and on rejected certificates and instances, each
commented with a condition it breaks (one of them a certificate for the triangle `0 - 1 - 2`), and
run the raw check on encodings, one of which writes the number of vertices in a noncanonical way.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoPerfectMatchingsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings

-- The four-cycle `0 - 1 - 2 - 3 - 0` with at most two blocks, the instance of the last regression
-- example in `PartitionIntoPerfectMatchingsWanted.lean`.
private abbrev square : PartitionIntoPerfectMatchingsInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2)

-- Blocks `{0, 1}` and `{2, 3}`, with partners `0 ↔ 1` and `2 ↔ 3`, the partition of that example.
private abbrev squareCert : List ℕ × List ℕ × List ℕ := ([0, 1, 2, 3], [0, 0, 1, 1], [1, 0, 3, 2])

example : check square squareCert = true := by decide

-- Blocks `{1, 2}` and `{3, 0}` work as well.
example : check square ([0, 1, 2, 3], [1, 0, 0, 1], [3, 2, 1, 0]) = true := by decide

-- One block for all four vertices: `1` and `2` share it but are not partners.
example : check square ([0, 1, 2, 3], [0, 0, 0, 0], [1, 0, 3, 2]) = false := by decide

-- A block index that is not below `K = 2`.
example : check square ([0, 1, 2, 3], [0, 0, 2, 2], [1, 0, 3, 2]) = false := by decide

-- A partner that is not a neighbour: `0` and `2` are not joined by an edge.
example : check square ([0, 1, 2, 3], [0, 1, 0, 1], [2, 3, 0, 1]) = false := by decide

-- The vertex list must be `0, 1, 2, 3` in order and complete.
example : check square ([1, 0, 2, 3], [0, 0, 1, 1], [1, 0, 3, 2]) = false := by decide
example : check square ([0, 1, 2], [0, 0, 1, 1], [1, 0, 3, 2]) = false := by decide
example : check square ([0, 1, 2, 4], [0, 0, 1, 1], [1, 0, 3, 2]) = false := by decide

-- The bound must satisfy `0 < K ≤ n`.
example : check (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 0) squareCert = false := by decide
example : check (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 5) squareCert = false := by decide

-- A repeated edge makes the instance malformed.
example : check (4, [(0, 1), (1, 2), (2, 3), (3, 0), (1, 0)], 2) squareCert = false := by decide

-- In the triangle `0 - 1 - 2` with two blocks, `2` has no partner in its own block.
example : check (3, [(0, 1), (1, 2), (2, 0)], 2) ([0, 1, 2], [0, 0, 1], [1, 0, 0]) = false := by
  decide

-- The raw check on the canonical encodings.
example : checkRaw (bitEncode square) (bitEncode squareCert) = true := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- `[false, false]` is a second, noncanonical way to write `4`; the raw check reads its value.
example :
    checkRaw (delimit [false, false] ++ bitEncode square.2) (bitEncode squareCert) = true := by
  have h : bitDecode (α := PartitionIntoPerfectMatchingsInstance)
      (delimit [false, false] ++ bitEncode square.2) = some square := by
    decide
  rw [checkRaw_eq h (bitDecode_bitEncode _)]
  decide

end CSLibExtTest.Complexity.NPComplete.PartitionIntoPerfectMatchingsMemNP
