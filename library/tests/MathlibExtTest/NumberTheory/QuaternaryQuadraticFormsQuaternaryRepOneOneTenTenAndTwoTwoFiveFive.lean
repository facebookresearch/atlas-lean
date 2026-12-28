/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuaternaryQuadraticFormsQuaternaryRepOneOneTenTenAndTwoTwoFiveFive
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for the two quaternary representation formulas
-/

open scoped ArithmeticFunction.sigma
open MetaMathlibExt

namespace MathlibExtTest

section

variable (b₁ b₂ b₃ : ℕ → ℂ)
variable (hb₁ : ∀ q : ℂ, ‖q‖ < 1 →
  HasSum (fun n => b₁ n * q ^ n)
    (q * QPochhammer.qPochhammerInfRaw (q ^ 2) (q ^ 2) ^ 2 *
      QPochhammer.qPochhammerInfRaw (q ^ 10) (q ^ 10) ^ 2))
variable (hb₂ : ∀ q : ℂ, ‖q‖ < 1 →
  HasSum (fun n => b₂ n * q ^ n)
    (q ^ 2 * QPochhammer.qPochhammerInfRaw (q ^ 4) (q ^ 4) ^ 2 *
      QPochhammer.qPochhammerInfRaw (q ^ 20) (q ^ 20) ^ 2))
variable (hb₃ : ∀ q : ℂ, ‖q‖ < 1 →
  HasSum (fun n => b₃ n * q ^ n)
    (q ^ 3 * QPochhammer.qPochhammerInfRaw (q ^ 4) (q ^ 4) ^ 5 *
      QPochhammer.qPochhammerInfRaw (q ^ 10) (q ^ 10) *
      QPochhammer.qPochhammerInfRaw (q ^ 40) (q ^ 40) ^ 2 /
      (QPochhammer.qPochhammerInfRaw (q ^ 2) (q ^ 2) *
        QPochhammer.qPochhammerInfRaw (q ^ 8) (q ^ 8) ^ 2 *
        QPochhammer.qPochhammerInfRaw (q ^ 20) (q ^ 20))))

local notation "N₁" n:max =>
  ((Set.ncard (Set.ofPred fun x : Fin 4 → ℤ =>
  1 * x 0 ^ 2 + 1 * x 1 ^ 2 + 10 * x 2 ^ 2 + 10 * x 3 ^ 2 = (n : ℤ)) : ℕ) : ℂ)
local notation "N₂" n:max =>
  ((Set.ncard (Set.ofPred fun x : Fin 4 → ℤ =>
  2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 5 * x 2 ^ 2 + 5 * x 3 ^ 2 = (n : ℤ)) : ℕ) : ℂ)

-- At 3 only the undilated divisor sum survives.
example :
    N₁ (3 : ℕ) = 8 / 3 + 10 / 3 * b₁ 3 + 8 / 3 * b₂ 3 + 4 * b₃ 3 ∧
    N₂ (3 : ℕ) = 8 / 3 - 2 / 3 * b₁ 3 + 8 / 3 * b₂ 3 - 4 * b₃ 3 := by
  have h3 : σ 1 3 = 4 := by decide
  have h :=
    quaternaryRep_one_one_ten_ten_and_two_two_five_five b₁ b₂ b₃ hb₁ hb₂ hb₃ 3 (by decide)
  norm_num [h3] at h ⊢
  exact h

-- At 40 all eight dilations contribute to the sum, while the third cusp term cancels.
example : N₁ (40 : ℕ) + N₂ (40 : ℕ) = 88 + 8 / 3 * b₁ 40 + 16 / 3 * b₂ 40 := by
  obtain ⟨h₁, h₂⟩ :=
    quaternaryRep_one_one_ten_ten_and_two_two_five_five b₁ b₂ b₃ hb₁ hb₂ hb₃ 40 (by decide)
  have h40 : σ 1 40 = 90 := by decide
  have h20 : σ 1 20 = 42 := by decide
  have h10 : σ 1 10 = 18 := by decide
  have h8 : σ 1 8 = 15 := by decide
  have h5 : σ 1 5 = 6 := by decide
  have h4 : σ 1 4 = 7 := by decide
  have h2 : σ 1 2 = 3 := by decide
  have h1 : σ 1 1 = 1 := by decide
  norm_num [h40, h20, h10, h8, h5, h4, h2, h1] at h₁ h₂
  simp only [one_mul]
  linear_combination h₁ + h₂

end

end MathlibExtTest
