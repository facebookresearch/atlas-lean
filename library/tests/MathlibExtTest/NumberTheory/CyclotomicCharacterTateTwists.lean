/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.NumberTheory.CyclotomicCharacterTateTwists

/-!
# Tests for cyclotomic characters and Tate twists

The first example tests fourth roots in characteristic five. The second checks the character
on ninth roots over the rationals, using its integral component at three.
-/

namespace Field

example :
    letI _fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∀ (σ : absoluteGaloisGroup (ZMod 5)),
    ∃ a : ℤ, ∀ z : (AlgebraicClosure (ZMod 5))ˣ, z ^ 4 = 1 →
      (show AlgebraicClosure (ZMod 5) ≃ₐ[ZMod 5] AlgebraicClosure (ZMod 5) from σ) z =
        (z ^ a : (AlgebraicClosure (ZMod 5))ˣ) := by
  let _fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro σ
  obtain ⟨_, _, _, hχ, _⟩ := exists_cyclotomicCharacter_tateTwists.{0, 0, 0} (ZMod 5)
  have hc : PrimeToChar (ZMod 5) 4 := Or.inr (by rw [ZMod.ringChar_zmod_n]; decide)
  obtain ⟨⟨a, ha⟩, hact⟩ := hχ 4 (by decide) hc σ
  exact ⟨a, hact a ha⟩

example (σ : absoluteGaloisGroup ℚ) (ζ : AlgebraicClosure ℚ) (hζ : ζ ^ 9 = 1) :
    (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) ζ =
      ζ ^ (PadicInt.toZModPow 2 (ellCharacter ℚ 3 σ : ℤ_[3])).val := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hp, _⟩ := exists_cyclotomicCharacter_tateTwists.{0, 0, 0} ℚ
  let p : CyclotomicPrimes ℚ := ⟨⟨3, Nat.prime_three⟩, by simp⟩
  exact (hp p).2.2.2.1 σ 2 ζ hζ

end Field
