/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.StrictDivisorPowerSubmultiplicativity
import Mathlib.Tactic

open ArithmeticFunction

example (k : ℕ) : sigma k (6 * 15) < sigma k 6 * sigma k 15 := by
  obtain ⟨h, eq⟩ := sigma_mul_le_and_eq_iff_coprime (by decide : 0 < 6) (by decide : 0 < 15) k
  exact lt_of_le_of_ne h (fun he ↦ (by decide : ¬ Nat.Coprime 6 15) (eq.mp he))

example : (12 * 25).divisors.card = (12 : ℕ).divisors.card * (25 : ℕ).divisors.card := by
  simpa [sigma_zero_apply] using ((sigma_mul_le_and_eq_iff_coprime
    (by decide : 0 < 12) (by decide : 0 < 25) 0).2.mpr (by decide))
