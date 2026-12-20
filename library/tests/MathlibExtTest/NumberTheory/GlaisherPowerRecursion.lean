/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GlaisherPowerRecursion

/-!
# Endpoint tests for the square shifts

At the first two positive squares the signed correction changes sign. At two,
which is not a square, it vanishes.
-/

open MetaMathlibExt

private def cubeSum (n : ℕ) := ∑ d ∈ n.divisors, (-1 : ℤ) ^ (d - 1) * (d : ℤ) ^ 3

private def correction (n : ℕ) := (n : ℤ) * cubeSum n - 2 * ∑ j ∈ Finset.Icc 1 n,
  (-1) ^ j * (9 * (j : ℤ) ^ 2 - n) * cubeSum (n - j ^ 2)

private lemma correction_eq (n : ℕ) (hn : 0 < n) :
    correction n = if IsSquare n then (-1) ^ (n - 1) * (n : ℤ) else 0 :=
  (glaisher_power_recursion_divisor_identities n hn).2.2.2.1

example : correction 1 = 1 := by
  rw [correction_eq 1 (by decide), ite_eq_left (show IsSquare (1 : ℕ) from ⟨1, rfl⟩)]
  rfl

example : correction 2 = 0 := by
  have h : ¬IsSquare (2 : ℕ) := by
    rintro ⟨j, hj⟩
    by_cases hj' : j ≤ 1
    · have := Nat.mul_le_mul hj' hj'; omega
    · have := Nat.mul_le_mul (show 2 ≤ j by omega) (show 2 ≤ j by omega); omega
  rw [correction_eq 2 (by decide), ite_eq_right h]

example : correction 4 = -4 := by
  rw [correction_eq 4 (by decide), ite_eq_left (show IsSquare (4 : ℕ) from ⟨2, rfl⟩)]
  rfl
