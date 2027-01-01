/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourPrimePowerSum

/-! # Tests for primes completing a four-term prime-power divisibility -/

namespace MathlibExtTest.FourPrimePowerSum

open MetaMathlibExt

variable (H : ∀ a f g : ℕ, 1 ≤ a → a ≤ f → Nat.Coprime a f → 4 ∣ f → g.Prime → Odd g →
  g ∣ f → jacobiSym g a = -1 →
  ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD f] ∧ IsPrimitiveRoot (g : ZMod p) (p - 1))

include H

-- The prime 3 and primes congruent to 1 modulo 3 can occur together.
example (B : ℕ) : ∃ s > B, s.Prime ∧
    {x : ℕ × ℕ × ℕ × ℕ | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2 ∧
      7 * 3 * 13 * s ∣ 7 ^ x.1 + 3 ^ x.2.1 + 13 ^ x.2.2.1 + s ^ x.2.2.2}.Infinite := by
  obtain ⟨s, ⟨hs, _, _, _, h⟩, hB⟩ := Set.infinite_iff_exists_gt.mp
    (infinite_primes_dvd_four_prime_power_sum H 7 3 13 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) B
  exact ⟨s, hB, hs, h⟩

-- Here only the first prime meets the congruence condition, via 5 modulo 8.
example : {s : ℕ | s.Prime ∧ ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    5 * 7 * 17 * s ∣ 5 ^ a + 7 ^ b + 17 ^ c + s ^ d}.Infinite := by
  apply (infinite_primes_dvd_four_prime_power_sum H 5 7 17 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono
  rintro s ⟨hs, _, _, _, h⟩
  obtain ⟨⟨a, b, c, d⟩, he⟩ := h.nonempty
  exact ⟨hs, a, b, c, d, he⟩

end MathlibExtTest.FourPrimePowerSum
