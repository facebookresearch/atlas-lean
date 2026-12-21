/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.AdditionalKeyMemNP

/-!
# ADDITIONAL KEY verifier tests

The examples exercise a dependency chain in reverse order, a repeated attribute, minimality,
known keys and a malformed certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AdditionalKey

open MetaMathlibExt.BitstringEncoding

example : additionalKeyDec ∈ Cslib.Complexity.NP := additionalKey_mem_NP

-- The first dependency only fires on a later pass. Repeating 0 does not change the key.
private def chain : AdditionalKeyInstance := (3, [([1], [2]), ([0], [1])], [0, 2], [])

example : verify (bitEncode chain, bitEncode ([0, 0] : List ℕ)) = true := by
  apply (verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)).mpr
  unfold chain WellFormed IsKey Bounded
  decide

-- The full scheme determines itself but is not minimal.
example : verify (bitEncode chain, bitEncode ([0, 2] : List ℕ)) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold chain WellFormed IsKey Bounded
  decide

-- A different listing of the same set is not a new key.
example : verify (bitEncode ((2, [], [0, 1], [[1, 0]]) : AdditionalKeyInstance),
    bitEncode ([0, 1] : List ℕ)) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed IsKey Bounded
  decide

-- The shorter payload `[false]` also represents the name 2.
example : verify (bitEncode ((3, [], [2], []) : AdditionalKeyInstance),
    delimit [false]) = true := by
  have h : bitDecode (α := List ℕ) (delimit [false]) = some [2] := rfl
  apply (verify_iff (bitDecode_bitEncode _) h).mpr
  unfold WellFormed IsKey Bounded
  decide

example : verify (bitEncode chain, [true]) = false := by
  have h : bitDecode (α := List ℕ) [true] = none := rfl
  simp [verify, h]

end MetaMathlibExt.Complexity.NPComplete.AdditionalKey
