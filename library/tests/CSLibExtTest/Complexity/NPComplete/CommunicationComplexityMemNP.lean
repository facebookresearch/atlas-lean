/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.CommunicationComplexityMemNP

/-!
# COMMUNICATION COMPLEXITY NP membership tests

The tests run the check on a matrix whose entry is `true` exactly in column `0`: a one-bit tree
passes, while trees with swapped leaf outputs or an inner node at level `K` fail. The bitstring
verifier, run directly on the encodings, accepts the one-bit tree and rejects the tree with an
inner node at level `K`. With the bound `K = 0` the instance is malformed and a single leaf
is rejected; on the `2 × 2` equality matrix the one-bit tree is rejected; and a well-formed matrix
with no rows is accepted with no nodes.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CommunicationComplexity

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)

/-- Two rows and two columns: the entry is `true` exactly in column `0`. -/
private abbrev column0 : CommunicationComplexityInstance := (2, [[true, false], [true, false]], 1)

/-- The second player sends whether his column is `0`; the leaf for bit `false` (node `1`) outputs
`false` on column `1`, and the leaf for bit `true` (node `2`) outputs `true` on column `0`. -/
private abbrev oneBit : List ((ℕ × ℕ) × (List (Bool × Bool) × List (Bool × Bool)) × (ℕ × ℕ)) :=
  [((3, 0), ([(true, false), (true, false)], [(true, true), (true, false)]), (1, 2)),
    ((0, 1), ([(true, false), (true, false)], [(false, false), (true, false)]), (0, 0)),
    ((1, 1), ([(true, false), (true, false)], [(true, false), (false, false)]), (0, 0))]

-- The check passes, and so does the verifier on the encodings.
example : check column0 oneBit = true := by decide
example : verify (bitEncode column0, bitEncode oneBit) = true := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- The leaves with their outputs swapped are rejected.
example : check column0
    [((3, 0), ([(true, false), (true, false)], [(true, true), (true, false)]), (1, 2)),
      ((1, 1), ([(true, false), (true, false)], [(false, false), (true, false)]), (0, 0)),
      ((0, 1), ([(true, false), (true, false)], [(true, false), (false, false)]), (0, 0))] =
    false := by decide

-- With bound `K = 0` the instance is malformed, so even a single-leaf certificate is rejected.
example : check (2, [[true, true], [true, true]], 0)
    [((1, 0), ([(true, false), (true, false)], [(true, false), (true, false)]), (0, 0))] =
    false := by decide

/-- A two-level tree on `column0`'s matrix: the second player sends whether his column is `0`;
on column `1` the first player then sends her row (node `1`, at level `1`), and every leaf is
correct. -/
private abbrev twoBits :
    List ((ℕ × ℕ) × (List (Bool × Bool) × List (Bool × Bool)) × (ℕ × ℕ)) :=
  [((3, 0), ([(true, false), (true, false)], [(true, true), (true, false)]), (1, 2)),
    ((2, 1), ([(true, false), (true, true)], [(false, false), (true, false)]), (3, 4)),
    ((1, 1), ([(true, false), (true, false)], [(true, false), (false, false)]), (0, 0)),
    ((0, 2), ([(true, false), (false, false)], [(false, false), (true, false)]), (0, 0)),
    ((0, 2), ([(false, false), (true, false)], [(false, false), (true, false)]), (0, 0))]

-- With `K = 2` the tree passes; with `K = 1` its inner node at level `1` is rejected.
example : check (2, [[true, false], [true, false]], 2) twoBits = true := by decide
example : check (2, [[true, false], [true, false]], 1) twoBits = false := by decide

-- The bitstring verifier itself, on the encodings: it accepts the one-bit tree and rejects the
-- two-level tree at `K = 1`.
example : verify (bitEncode column0, bitEncode oneBit) = true := by decide +kernel
example : verify (bitEncode column0, bitEncode twoBits) = false := by decide +kernel

-- On the `2 × 2` equality matrix, the same one-bit tree is rejected.
example : check (2, [[true, false], [false, true]], 1) oneBit = false := by decide

-- A well-formed matrix with no rows is accepted with no nodes.
example : check (3, [], 1) [] = true := by decide

end MetaMathlibExt.Complexity.NPComplete.CommunicationComplexity
