/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CompletelyAdditiveHeightMatulaIsGreatestLevel
import MathlibExt.NumberTheory.CompletelyAdditiveHeight.Iterative
import MathlibExt.NumberTheory.CompletelyAdditiveHeightExistsHeightFunctionWithProfile

/-! # Tests for the largest integer at each Matula height -/

namespace MathlibExtTest.NumberTheory.CompletelyAdditiveHeightMatulaIsGreatestLevel

open MetaMathlibExt

-- Matula's recurrence has a completely additive solution, so the hypotheses can be met.
example : ∃ H : ℕ → ℕ, IsCompletelyAdditiveNat H ∧
    ∀ i, 1 ≤ i → H (nthPrimeOne i) = H i + 1 := by
  have hdiv (i r : ℕ) (hi : 1 ≤ i) (hr : 1 ≤ r) (hdvd : nthPrimeOne r ∣ id i) : r < i := by
    have hle := Nat.le_of_dvd hi hdvd
    have hlow := Nat.add_two_le_nth_prime (r - 1)
    change r - 1 + 2 ≤ nthPrimeOne r at hlow
    omega
  obtain ⟨⟨H, hH, hM⟩, -⟩ := isHeightFunction_of_iterative id rfl hdiv
    (fun t _ => (Set.finite_singleton t).subset fun i hi => hi.2) le_rfl
  exact ⟨H, hH, hM⟩

private theorem nthPrimeOne_eight : nthPrimeOne 8 = 19 := by
  have h := nthPrimeOne_count 19 (by decide)
  rwa [show Nat.count Nat.Prime 19 = 7 by decide] at h

private theorem nthPrimeOne_nineteen : nthPrimeOne 19 = 67 := by
  have h := nthPrimeOne_count 67 (by decide)
  rwa [show Nat.count Nat.Prime 67 = 18 by decide] at h

-- The first case: the largest integer of height four is the eighth prime, `19`.
theorem isGreatest_height_four {H : ℕ → ℕ} (hH : IsCompletelyAdditiveNat H)
    (hM : ∀ i, 1 ≤ i → H (nthPrimeOne i) = H i + 1) :
    IsGreatest {m : ℕ | 0 < m ∧ H m = 4} 19 := by
  simpa only [matulaMax_four, nthPrimeOne_eight] using matula_isGreatest_level hH hM le_rfl

-- A recursive case: the largest integer of height five is `p₁₉ = 67`.
example {H : ℕ → ℕ} (hH : IsCompletelyAdditiveNat H)
    (hM : ∀ i, 1 ≤ i → H (nthPrimeOne i) = H i + 1) :
    IsGreatest {m : ℕ | 0 < m ∧ H m = 5} 67 := by
  simpa only [matulaMax_succ le_rfl, matulaMax_four, nthPrimeOne_eight, nthPrimeOne_nineteen]
    using matula_isGreatest_level hH hM (n := 5) (by decide)

-- The level of height four has smaller members, such as `16 = 2 ^ 4`, and no member above `19`.
example {H : ℕ → ℕ} (hH : IsCompletelyAdditiveNat H)
    (hM : ∀ i, 1 ≤ i → H (nthPrimeOne i) = H i + 1) :
    H 16 = 4 ∧ ∀ m, 19 < m → H m ≠ 4 := by
  have h₂ : H 2 = 1 := by
    simpa only [nthPrimeOne_one_two_three.1, hH.map_one] using hM 1 le_rfl
  have h₄ : H 4 = 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, hH 2 2 (by decide) (by decide), h₂]
  refine ⟨by rw [show (16 : ℕ) = 4 * 4 from rfl, hH 4 4 (by decide) (by decide), h₄], ?_⟩
  intro m hm hmH
  have := (isGreatest_height_four hH hM).2 ⟨by omega, hmH⟩
  omega

-- Below height three the conclusion fails: `P(2) = 8` has height three, not two.
example {H : ℕ → ℕ} (hH : IsCompletelyAdditiveNat H)
    (hM : ∀ i, 1 ≤ i → H (nthPrimeOne i) = H i + 1) :
    ¬ IsGreatest {m : ℕ | 0 < m ∧ H m = 2} (matulaMax 2) := by
  have h₂ : H 2 = 1 := by
    simpa only [nthPrimeOne_one_two_three.1, hH.map_one] using hM 1 le_rfl
  have h₄ : H 4 = 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, hH 2 2 (by decide) (by decide), h₂]
  have h₈ : H 8 = 3 := by
    rw [show (8 : ℕ) = 2 * 4 from rfl, hH 2 4 (by decide) (by decide), h₂, h₄]
  rintro ⟨⟨-, h⟩, -⟩
  rw [show matulaMax 2 = 8 from rfl, h₈] at h
  omega

end MathlibExtTest.NumberTheory.CompletelyAdditiveHeightMatulaIsGreatestLevel
