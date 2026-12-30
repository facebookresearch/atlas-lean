/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.InformationRetrieval.UnaryCode

/-! # Tests for the unary code on positive integers -/

namespace Cslib.InformationRetrieval

/-- The unary codeword of `1` is the single bit `0`. -/
example : unaryEncode 1 = [false] := by
  rw [unaryEncode_eq]
  rfl

/-- The unary codeword of `4` is `1110`, as in the source's table of codes. -/
example : unaryEncode 4 = [true, true, true, false] := by
  rw [unaryEncode_eq]
  rfl

/-- Decoding `1110` followed by the bit `1` gives `4` and the unread suffix `1`. -/
example : unaryDecodeOne [true, true, true, false, true] = some (4, [true]) :=
  unaryDecodeOne_replicate_append 3 [true]

/-- Every unary codeword followed by any suffix decodes to its integer and that suffix. -/
example (x : ℕ+) (t : List Bool) : unaryDecodeOne (unaryEncode x ++ t) = some (x, t) := by
  rw [unaryEncode_eq, List.append_assoc, List.singleton_append,
    unaryDecodeOne_replicate_append]
  congr 2
  exact PNat.succPNat_natPred x

/-- The empty bit list is rejected. -/
example : unaryDecodeOne [] = none :=
  (unaryDecodeOne_eq_none_iff []).2 (by simp)

/-- The bit list `11`, ones alone, is rejected. -/
example : unaryDecodeOne [true, true] = none :=
  (unaryDecodeOne_eq_none_iff _).2 (by simp)

/-- The bit list `100`, which contains a zero, is not rejected. -/
example : unaryDecodeOne [true, false, false] ≠ none :=
  fun h => (unaryDecodeOne_eq_none_iff _).1 h (by simp)

end Cslib.InformationRetrieval
