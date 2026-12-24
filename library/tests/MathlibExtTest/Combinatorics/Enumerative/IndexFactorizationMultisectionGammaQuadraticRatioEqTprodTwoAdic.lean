/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.IndexFactorizationMultisectionGammaQuadraticRatioEqTprodTwoAdic

namespace MathlibExtTest.Combinatorics.Enumerative.IndexFactorizationMultisectionGammaQuadraticRatioEqTprodTwoAdic

open MetaMathlibExt

-- A repeated root gives two copies of Γ(1) in the normalisation at zero.
example : gammaQuadraticRatio 1 1 0 = 1 := by
  apply gammaQuadraticRatio_zero_right _ _ one_ne_zero
  norm_num [Complex.zero_cpow]

-- At `(a, b, z) = (1, 2, 1/2)` the first quadratic is `(m + 1) ^ 2 + 1 > 0` on integers.
private theorem hb_one_two_half (m : ℤ) : (m : ℂ) ^ 2 + 2 * (1 : ℂ) * m + 2 ≠ 0 := by
  intro hcon
  have hcast : (m : ℂ) ^ 2 + 2 * (1 : ℂ) * m + 2 = (((m ^ 2 + 2 * m + 2 : ℤ)) : ℂ) := by
    push_cast
    ring
  rw [hcast] at hcon
  have hX0 : m ^ 2 + 2 * m + 2 = 0 := by exact_mod_cast hcon
  have hsq : (0 : ℤ) ≤ (m + 1) ^ 2 := sq_nonneg _
  have hcon2 : (m + 1) ^ 2 + 1 = 0 := by linear_combination hX0
  linarith

-- At `(a, b, z) = (1, 2, 1/2)` the second quadratic is `(m + 1) ^ 2 + 1 / 2 > 0`.
private theorem hz_one_two_half (m : ℤ) :
    (m : ℂ) ^ 2 + 2 * (1 : ℂ) * m + 2 - 1 / 2 ≠ 0 := by
  intro hcon
  have hcast : (m : ℂ) ^ 2 + 2 * (1 : ℂ) * m + 2 - 1 / 2
      = ((((m : ℝ) ^ 2 + 2 * m + 3 / 2 : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [hcast] at hcon
  have hX0 : (m : ℝ) ^ 2 + 2 * m + 3 / 2 = 0 := by exact_mod_cast hcon
  have hsq : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := sq_nonneg _
  have hcon2 : ((m : ℝ) + 1) ^ 2 + 1 / 2 = 0 := by linear_combination hX0
  linarith

-- The dissection at `(1, 2, 1/2)`.
example : gammaQuadraticRatio 1 2 (1 / 2)
    = ∏' j : ℕ, gammaQuadraticRatio (1 / 2 ^ (j + 1) - 1 / 2)
        (1 / 4 - 1 / 2 ^ (j + 1) + 2 / 2 ^ (2 * j + 2)) ((1 / 2) / 2 ^ (2 * j + 2)) :=
  gammaQuadraticRatio_eq_tprod_twoAdic 1 2 (1 / 2) (fun m _ => hb_one_two_half m)
    (fun m _ => hz_one_two_half m)

-- At `(a, b, z) = (0, 1, 1/2)` the first quadratic is `m ^ 2 + 1 > 0` on integers.
private theorem hb_zero_one_half (m : ℤ) : (m : ℂ) ^ 2 + 2 * (0 : ℂ) * m + 1 ≠ 0 := by
  intro hcon
  have hcast : (m : ℂ) ^ 2 + 2 * (0 : ℂ) * m + 1 = (((m ^ 2 + 1 : ℤ)) : ℂ) := by
    push_cast
    ring
  rw [hcast] at hcon
  have hX0 : m ^ 2 + 1 = 0 := by exact_mod_cast hcon
  have hsq : (0 : ℤ) ≤ m ^ 2 := sq_nonneg _
  linarith

-- At `(a, b, z) = (0, 1, 1/2)` the second quadratic is `m ^ 2 + 1 / 2 > 0`.
private theorem hz_zero_one_half (m : ℤ) :
    (m : ℂ) ^ 2 + 2 * (0 : ℂ) * m + 1 - 1 / 2 ≠ 0 := by
  intro hcon
  have hcast : (m : ℂ) ^ 2 + 2 * (0 : ℂ) * m + 1 - 1 / 2
      = ((((m : ℝ) ^ 2 + 1 / 2 : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [hcast] at hcon
  have hX0 : (m : ℝ) ^ 2 + 1 / 2 = 0 := by exact_mod_cast hcon
  have hsq : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
  linarith

-- The dissection at `(0, 1, 1/2)`.
example : gammaQuadraticRatio 0 1 (1 / 2)
    = ∏' j : ℕ, gammaQuadraticRatio (0 / 2 ^ (j + 1) - 1 / 2)
        (1 / 4 - 0 / 2 ^ (j + 1) + 1 / 2 ^ (2 * j + 2)) ((1 / 2) / 2 ^ (2 * j + 2)) :=
  gammaQuadraticRatio_eq_tprod_twoAdic 0 1 (1 / 2) (fun m _ => hb_zero_one_half m)
    (fun m _ => hz_zero_one_half m)

-- The `j = 0` factor at `(1, 2, 1/2)` has parameters `(0, 1/4, 1/8)`.
example : gammaQuadraticRatio (1 / 2 ^ (0 + 1) - 1 / 2)
      (1 / 4 - 1 / 2 ^ (0 + 1) + 2 / 2 ^ (2 * 0 + 2)) ((1 / 2) / 2 ^ (2 * 0 + 2))
    = gammaQuadraticRatio 0 (1 / 4) (1 / 8) := by
  congr 1 <;> norm_num

-- The second hypothesis is not vacuous: at `(0, 1, 2)` it fails at `m = -1`.
example : ¬ ∀ m : ℤ, (0 ≤ m ∨ ∃ j : ℕ, m = -2 ^ j) →
    (m : ℂ) ^ 2 + 2 * (0 : ℂ) * m + 1 - 2 ≠ 0 := by
  intro h
  have h1 := h (-1) (Or.inr ⟨0, by norm_num⟩)
  rw [show (((-1 : ℤ)) : ℂ) = -1 by simp] at h1
  norm_num at h1

-- The first hypothesis is not vacuous: at `(1, 1, 0)` it fails at `m = -1`.
example : ¬ ∀ m : ℤ, (0 ≤ m ∨ ∃ j : ℕ, m = -2 ^ j) →
    (m : ℂ) ^ 2 + 2 * (1 : ℂ) * m + 1 ≠ 0 := by
  intro h
  have h1 := h (-1) (Or.inr ⟨0, by norm_num⟩)
  rw [show (((-1 : ℤ)) : ℂ) = -1 by simp] at h1
  norm_num at h1

-- The first hypothesis is not vacuous: at `(0, -1, 0)` it fails at `m = 1`.
example : ¬ ∀ m : ℤ, (0 ≤ m ∨ ∃ j : ℕ, m = -2 ^ j) →
    (m : ℂ) ^ 2 + 2 * (0 : ℂ) * m + -1 ≠ 0 := by
  intro h
  have h1 := h 1 (Or.inl zero_le_one)
  rw [show ((1 : ℤ) : ℂ) = 1 by simp] at h1
  norm_num at h1

end MathlibExtTest.Combinatorics.Enumerative.IndexFactorizationMultisectionGammaQuadraticRatioEqTprodTwoAdic
