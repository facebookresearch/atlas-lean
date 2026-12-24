/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ComparativeDivisibilityMemNP

/-! # Tests of the comparative divisibility verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ComparativeDivisibility

open MetaMathlibExt.BitstringEncoding

example : comparativeDivisibilityDec ∈ Cslib.Complexity.NP := comparativeDivisibility_mem_NP

-- The instances `([2, 4], [3])` and `([3], [6])` are those of the definition tests in
-- `CSLibExtTest/Complexity/NPComplete/ComparativeDivisibilityDefs.lean`.

-- The divisor `2` divides both entries `2` and `4` of the first sequence and leaves the
-- remainder `1` on the entry `3` of the second.
example : verify (bitEncode (([2, 4], [3]) : ComparativeDivisibilityInstance),
    bitEncode (((2, 0), ([((1, 0), true), ((2, 0), true)], [((1, 1), false)])) : Cert)) =
      true :=
  (verify_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)).mpr (by decide)

-- A set flag needs the remainder `0`.
example : verify (bitEncode (([2, 4], [3]) : ComparativeDivisibilityInstance),
    bitEncode (((2, 1), ([((1, 0), true), ((2, 0), true)], [((1, 1), true)])) : Cert)) =
      false := by
  rw [Bool.eq_false_iff, Ne, verify_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- The remainder must be smaller than the divisor.
example : verify (bitEncode (([5], []) : ComparativeDivisibilityInstance),
    bitEncode (((2, 0), ([((1, 3), false)], [])) : Cert)) = false := by
  rw [Bool.eq_false_iff, Ne, verify_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- The divisor `3` divides the entry `3` and the entry `6`: one entry on each side is not more.
example : verify (bitEncode (([3], [6]) : ComparativeDivisibilityInstance),
    bitEncode (((3, 1), ([((1, 0), true)], [((2, 0), true)])) : Cert)) = false := by
  rw [Bool.eq_false_iff, Ne, verify_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- An entry `0` makes the instance malformed, although every positive divisor divides it.
example : verify (bitEncode (([0], []) : ComparativeDivisibilityInstance),
    bitEncode (((1, 0), ([((0, 0), true)], [])) : Cert)) = false := by
  rw [Bool.eq_false_iff, Ne, verify_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- The divisor is read from the noncanonical payload `[false]`, which stands for `2`.
example : verify (bitEncode (([6], [9]) : ComparativeDivisibilityInstance),
    delimit (delimit [false]) ++
      bitEncode (([((3, 0), true)], [((4, 1), false)]) : List Entry × List Entry)) = true := by
  have h : bitDecode (α := Cert) (delimit (delimit [false]) ++
      bitEncode (([((3, 0), true)], [((4, 1), false)]) : List Entry × List Entry)) =
        some ((2, 0), ([((3, 0), true)], [((4, 1), false)])) := by decide +kernel
  exact (verify_decode (bitDecode_bitEncode _) h).mpr (by decide)

end MetaMathlibExt.Complexity.NPComplete.ComparativeDivisibility
