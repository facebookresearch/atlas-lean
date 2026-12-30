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
example : verify (delimit (encodeNat 3) ++ delimit (delimit [] ++ delimit [false]),
    bitEncode ([2] : List ℕ)) = true := by
  have hx : bitDecode (delimit (encodeNat 3) ++ delimit (delimit [] ++ delimit [false])) =
      some ((3, [[0, 2]]) : SetSplittingInstance) := by decide +kernel
  rw [verify_iff hx (bitDecode_bitEncode _)]
  simp [WellFormed]

-- Even a certificate that gives both colors cannot repair a row with two encodings of 2.
example (w : List Bool) : verify (delimit (encodeNat 3) ++
    delimit (delimit [] ++ delimit [false] ++ delimit [false, true]), w) = false := by
  have hx : bitDecode (delimit (encodeNat 3) ++
      delimit (delimit [] ++ delimit [false] ++ delimit [false, true])) =
      some ((3, [[0, 2, 2]]) : SetSplittingInstance) := by decide +kernel
  cases hw : bitDecode (α := List ℕ) w with
  | none => simp [verify, hw]
  | some t =>
    rw [Bool.eq_false_iff, ne_eq, verify_iff hx hw]
    simp [WellFormed]

-- A certificate must split every row, not just the first one.
example : verify (bitEncode ((3, [[0, 1], [1, 2]]) : SetSplittingInstance),
    bitEncode ([0] : List ℕ)) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp

-- The second entry equals the universe size, even though the row has both colors.
example : verify (bitEncode ((2, [[0, 2]]) : SetSplittingInstance),
    bitEncode ([0] : List ℕ)) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [WellFormed]

-- No rows need splitting, but a truncated certificate still fails to decode.
example : verify (bitEncode ((0, []) : SetSplittingInstance), []) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (t := []) rfl]
  simp [WellFormed]

example : verify (bitEncode ((0, []) : SetSplittingInstance), [true]) = false := by
  have hw : bitDecode (α := List ℕ) [true] = none := rfl
  simp [verify, hw]

end CSLibExtTest.Complexity.NPComplete.SetSplittingMemNP
