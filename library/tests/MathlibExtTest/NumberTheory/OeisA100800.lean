/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA100800

namespace MathlibExtTest.NumberTheory.OeisA100800

open MathlibExt.NumberTheory.OeisA100800Wanted

-- The first step takes 37 to 47, so divisibility requires a later iterate.
example : ∃ j, 2 ≤ j ∧ 37 ∣ Nat.iterate f j 37 := by
  have h := digitSumMultipleExists_holds 37 (by decide)
  unfold firstDigitSumMultiple at h
  dsimp only at h
  split at h
  next hex =>
    obtain ⟨k, hk⟩ := hex
    cases k with
    | zero => exact absurd hk (by decide)
    | succ k => exact ⟨k + 1 + 1, by omega, hk⟩
  next => exact (h rfl).elim

example : 0 < firstDigitSumMultiple 90 :=
  Nat.pos_of_ne_zero (digitSumMultipleExists_holds 90 (by decide))

end MathlibExtTest.NumberTheory.OeisA100800
