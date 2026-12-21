/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CryptarithmDefs

/-! # Tests for the base, digit order and letter restrictions of CRYPTARITHM -/

namespace CSLibExtTest.Complexity.NPComplete.CryptarithmDefs

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Cryptarithm

-- Most significant first, with a leading zero allowed.
example : wordValue 7 id [0, 2, 4] = 18 := by decide

-- Three distinct letters in base two.
example : cryptarithmDec (bitEncode ((2, [1], [2], [3]) : CryptarithmInstance)) = false := by
  simp only [cryptarithmDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => (by unfold WellFormed letters; decide : ¬WellFormed (2, [1], [2], [3])) h.1

-- The answer to an empty word or an undecodable input is negative.
example : cryptarithmDec (bitEncode ((10, [], [1], [1]) : CryptarithmInstance)) = false := by
  simp [cryptarithmDec, bitDecode_bitEncode, WellFormed]

example : cryptarithmDec [true] = false := rfl

end CSLibExtTest.Complexity.NPComplete.CryptarithmDefs
