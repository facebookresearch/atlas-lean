/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.Numerical3DMMemNP

/-!
# Tests for the NP membership of NUMERICAL 3-DIMENSIONAL MATCHING

The instance `A = (1, 2)`, `B = (2, 1)`, `C = (1, 1)` with target `4` is matched by `p = (0, 1)`
and `q = (1, 0)`: `1 + 2 + 1 = 4` and `2 + 1 + 1 = 4`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Numerical3DM

open MetaMathlibExt.BitstringEncoding

example : numerical3DMDec ∈ Cslib.Complexity.NP := numerical3DM_mem_NP

private def small : Numerical3DMInstance := ([1, 2], [2, 1], [1, 1], 4)

-- The certificate `(R, P, Q)` of `p = (0, 1)` and `q = (1, 0)`.
private def matched : List (ℕ × ℕ) × List ℕ × List ℕ := ([(0, 1), (1, 0)], [0, 1], [1, 0])

-- The check passes, and so does the verifier on the encodings.
example : check small matched = true := by decide
example : verify (bitEncode small, bitEncode matched) = true := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- With `B = (2, 5)`, `p = (0, 0)` makes both sums `4`, but it is not a permutation.
example : check ([1, 1], [2, 5], [1, 1], 4) ([(0, 0), (0, 1)], [0, 0], [0, 1]) = false := by
  decide

-- An index past the end of `B` is rejected, as is a list `P` that is not the column of `R`.
example : check small ([(0, 1), (2, 0)], [0, 2], [1, 0]) = false := by decide
example : check small ([(0, 1), (1, 0)], [1, 0], [1, 0]) = false := by decide

-- A wrong target, and lists `B` and `C` of different lengths, are rejected.
example : check ([1, 2], [2, 1], [1, 1], 5) matched = false := by decide
example : check ([1, 2], [2], [1, 1], 4) matched = false := by decide

-- On the encodings, the verifier rejects the repeated value of `p` above.
example : verify (bitEncode (([1, 1], [2, 5], [1, 1], 4) : Numerical3DMInstance),
    bitEncode (([(0, 0), (0, 1)], [0, 0], [0, 1]) : List (ℕ × ℕ) × List ℕ × List ℕ)) = false := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Bit strings that do not decode are rejected.
example : verify ([true], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.Numerical3DM
