/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CompletelyAdditiveHeightMatulaMin
import MathlibExt.NumberTheory.CompletelyAdditiveHeightExistsHeightFunctionWithProfile
import Mathlib.Tactic.IntervalCases

/-! # Tests for the least integer at each Matula height -/

namespace MathlibExtTest.NumberTheory.CompletelyAdditiveHeightMatulaMin

open MetaMathlibExt

-- Verify one least element in each residue class by checking the entire smaller range.
example {H : ℕ → ℕ} (hH : IsHeightFunction H)
    (hM : ∀ i, 1 ≤ i → H (nthPrimeOne i) = H i + 1) :
    IsLeast {m : ℕ | 0 < m ∧ H m = 2} 3 ∧
    IsLeast {m : ℕ | 0 < m ∧ H m = 3} 5 ∧
    IsLeast {m : ℕ | 0 < m ∧ H m = 4} 9 := by
  obtain ⟨hp₂, hp₃, hp₅⟩ := nthPrimeOne_one_two_three
  have hp₇ : nthPrimeOne 4 = 7 := nthPrimeOne_count 7 (by decide)
  have h₁ := hH.additive.map_one
  have h₂ : H 2 = 1 := by simpa only [hp₂, h₁] using hM 1 (by decide)
  have h₃ : H 3 = 2 := by simpa only [hp₃, h₂] using hM 2 (by decide)
  have h₅ : H 5 = 3 := by simpa only [hp₅, h₃] using hM 3 (by decide)
  -- Use the public characterization of level membership for products.
  have hproduct {p m k n : ℕ} (hp : p.Prime) (hm : 0 < m) (hk : 1 ≤ k) (hkn : k ≤ n / 2)
      (hpH : H p = k) (hmH : H m = n - k) : H (p * m) = n := by
    have hmem : p * m ∈ {a : ℕ | 0 < a ∧ H a = n} := by
      rw [heightLevel_eq_products_union_primes hH (by omega : 1 ≤ n)]
      exact Or.inl ⟨k, hk, hkn, p, m, hp, hpH, hm, hmH, rfl⟩
    exact hmem.2
  have h₄ : H 4 = 2 := hproduct (m := 2) (n := 2) Nat.prime_two (by decide) (by decide)
    (by decide) h₂ h₂
  have h₆ : H 6 = 3 := hproduct (m := 3) (n := 3) Nat.prime_two (by decide) (by decide)
    (by decide) h₂ h₃
  have h₇ : H 7 = 3 := by simpa only [hp₇, h₄] using hM 4 (by decide)
  have h₈ : H 8 = 3 := hproduct (m := 4) (n := 3) Nat.prime_two (by decide) (by decide)
    (by decide) h₂ h₄
  have h₉ : H 9 = 4 := hproduct (m := 3) (n := 4) Nat.prime_three (by decide) (by decide)
    (by decide) h₃ h₃
  refine ⟨⟨⟨by decide, h₃⟩, ?_⟩, ⟨⟨by decide, h₅⟩, ?_⟩, ⟨⟨by decide, h₉⟩, ?_⟩⟩
  all_goals
    rintro m ⟨hm, hmH⟩
    by_contra! hlt
    interval_cases m <;> omega

-- Client use beyond the initial heights, where the factor of five matters.
example {H : ℕ → ℕ} (hH : IsCompletelyAdditiveNat H)
    (hM : ∀ i, 1 ≤ i → H (nthPrimeOne i) = H i + 1) :
    IsLeast {m : ℕ | 0 < m ∧ H m = 7} 45 :=
  matula_isLeast_level hH hM (n := 7) (by decide)

end MathlibExtTest.NumberTheory.CompletelyAdditiveHeightMatulaMin
