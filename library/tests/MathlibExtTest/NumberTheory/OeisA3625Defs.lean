/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.OeisA3625Defs

namespace MathlibExt.NumberTheory.OeisA3625Wanted

example (p : ℕ) :
    IsPrimeThreeFiveSixModSeven p ↔ p.Prime ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :=
  Iff.rfl

example (p : ℕ) (h : IsPrimeThreeFiveSixModSeven p) : p.Prime := h.1

example : IsPrimeThreeFiveSixModSeven 3 := ⟨Nat.prime_three, Or.inl rfl⟩

example : IsPrimeThreeFiveSixModSeven 5 := ⟨Nat.prime_five, Or.inr (Or.inl rfl)⟩

example : ¬ IsPrimeThreeFiveSixModSeven 2 := by
  rintro ⟨-, h | h | h⟩ <;> omega

end MathlibExt.NumberTheory.OeisA3625Wanted
