/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.RegularBinarySum

/-! # Tests for exact sums of big-endian binary languages -/

namespace Cslib.Language

private abbrev sums (L K : Language Bool) : Language Bool :=
  {w | ∃ x ∈ L, ∃ y ∈ K, Nat.ofBitsBE w = Nat.ofBitsBE x + Nat.ofBitsBE y}

example {L K : Language Bool} (hL : L.IsRegular) (hK : K.IsRegular) : (sums L K).IsRegular :=
  IsRegular.binarySum hL hK

private theorem mem_singleton_sums (x y w : List Bool) :
    w ∈ sums {x} {y} ↔ Nat.ofBitsBE w = Nat.ofBitsBE x + Nat.ofBitsBE y := by
  constructor
  · rintro ⟨_, rfl, _, rfl, h⟩; exact h
  · exact fun h => ⟨x, rfl, y, rfl, h⟩

-- The empty output denotes zero even when neither input language contains the empty word.
example : [] ∈ sums {[false]} {[false, false]} := (mem_singleton_sums ..).2 rfl

-- An empty input adds zero, and extra output zeros do not change the big-endian value.
example : [false, true, false] ∈ sums {[]} {[true, false]} := (mem_singleton_sums ..).2 rfl

-- A required leading zero on the first input cannot impose a minimum length on the output.
example : [true, true] ∈ sums {[false, false, true, false]} {[true]} :=
  (mem_singleton_sums ..).2 rfl

-- 11 + 1 = 100: the carry increases the width beyond that of either input.
example : [true, false, false] ∈ sums {[true, true]} {[true]} := (mem_singleton_sums ..).2 rfl

-- Truncating that carry would incorrectly accept 00.
example : [false, false] ∉ sums {[true, true]} {[true]} := by rw [mem_singleton_sums]; decide

end Cslib.Language
