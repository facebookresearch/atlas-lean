/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowAddPowEqSqPowAddOneEqSq

open MathlibExt.NumberTheory.PowAddPowEqSqWanted

example (x z : ℕ) (h : 15 ^ x + 1 = z ^ 2) : x = 1 ∧ z = 4 := by
  obtain ⟨hx, hz⟩ := (pow_add_one_eq_sq 15 x z (by decide) (by decide)).mp h
  exact ⟨hx, Nat.pow_left_injective (by decide : 2 ≠ 0) hz⟩

example : 24 ^ 1 + 1 = 5 ^ 2 :=
  (pow_add_one_eq_sq 24 1 5 (by decide) (by decide)).mpr ⟨rfl, rfl⟩

example (z : ℕ) : 8 ^ 5 + 1 ≠ z ^ 2 := by
  intro h
  have := ((pow_add_one_eq_sq 8 5 z (by decide) (by decide)).mp h).1
  omega
