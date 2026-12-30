/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomialSmallPrimeFactorErdosProblem384

/-!
# Sharpness and exceptions for small prime factors of binomial coefficients
-/

namespace MathlibExtTest.NumberTheory.BinomialSmallPrimeFactorErdosProblem384

open MathlibExt.NumberTheory.BinomialSmallPrimeFactorErdosProblem384Wanted

-- The smallest admissible pair forces equality in the bound.
private theorem endpoint : ∃ p : ℕ, p.Prime ∧ p ∣ (4 : ℕ).choose 2 ∧ 2 * p = 4 := by
  obtain ⟨p, hp, hd, hl⟩ := binomialHasPrimeFactorAtMostHalf_holds 4 2
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨p, hp, hd, by have := hp.two_le; omega⟩

-- The upper half of the row can also force equality.
private theorem reflected_endpoint : ∃ p : ℕ, p.Prime ∧ p ∣ (6 : ℕ).choose 4 ∧ 2 * p = 6 := by
  obtain ⟨p, hp, hd, hl⟩ := binomialHasPrimeFactorAtMostHalf_holds 6 4
    (by decide) (by decide) (by decide) (by decide)
  have hne : p ≠ 2 := by
    rintro rfl
    exact (by decide : ¬2 ∣ (6 : ℕ).choose 4) hd
  exact ⟨p, hp, hd, by have := hp.two_le; omega⟩

private theorem exceptions (k : ℕ) (hk : k = 3 ∨ k = 4) :
    ¬∃ p : ℕ, p.Prime ∧ p ∣ (7 : ℕ).choose k ∧ 2 * p ≤ 7 := by
  rintro ⟨p, hp, hd, hl⟩
  have he : (7 : ℕ).choose k = 35 := by rcases hk with rfl | rfl <;> decide
  rw [he] at hd
  have : p = 2 ∨ p = 3 := by have := hp.two_le; omega
  rcases this with rfl | rfl <;> revert hd <;> decide

end MathlibExtTest.NumberTheory.BinomialSmallPrimeFactorErdosProblem384
