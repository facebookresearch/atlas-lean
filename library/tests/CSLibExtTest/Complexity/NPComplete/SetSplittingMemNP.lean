/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SetSplittingMemNP

/-! # Tests for the SET SPLITTING verifier -/

namespace CSLibExtTest.Complexity.NPComplete.SetSplittingMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.SetSplitting

example : setSplittingDec ∈ Cslib.Complexity.NP := setSplitting_mem_NP

-- A noncanonical payload for 2 matches the canonical 2 in the certificate.
example : (bitDecode (delimit (encodeNat 3) ++ delimit (delimit [] ++ delimit [false]))).elim
    false (fun i => check i [2]) = true := by decide +kernel

-- Even a certificate that gives both colors cannot repair a row with two encodings of 2.
example (t : List ℕ) : (bitDecode (delimit (encodeNat 3) ++
    delimit (delimit [] ++ delimit [false] ++ delimit [false, true]))).elim
    false (fun i => check i t) = false := by
  have hx : bitDecode (delimit (encodeNat 3) ++
      delimit (delimit [] ++ delimit [false] ++ delimit [false, true])) =
      some ((3, [[0, 2, 2]]) : SetSplittingInstance) := by decide +kernel
  rw [hx, Option.elim_some, Bool.eq_false_iff, ne_eq, check_iff]
  simp [WellFormed]

-- A certificate must split every row, not just the first one.
example : check (3, [[0, 1], [1, 2]]) [0] = false := by decide

-- The second entry equals the universe size, even though the row has both colors.
example : check (2, [[0, 2]]) [0] = false := by decide

-- No rows need splitting, but a truncated certificate still fails to decode.
example : check (0, []) [] = true := by decide

example : (bitDecode [true]).elim false (check (0, [])) = false := by decide

end CSLibExtTest.Complexity.NPComplete.SetSplittingMemNP
