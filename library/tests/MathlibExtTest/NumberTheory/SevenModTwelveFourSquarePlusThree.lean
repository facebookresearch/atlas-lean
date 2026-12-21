/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SevenModTwelveFourSquarePlusThree

open MetaMathlibExt

example : ∃ p : ℕ, p.Prime ∧ p % 12 = 7 ∧ p ∣ 199 ∧ p ≠ 7 := by
  obtain ⟨p, hp, hr, hd, hn⟩ := seven_mod_twelve_divisor_four_square_plus_three.2 [7]
    (by intro q h; obtain rfl := List.mem_singleton.mp h; decide)
  exact ⟨p, hp, hr, hd, by simpa using hn⟩
