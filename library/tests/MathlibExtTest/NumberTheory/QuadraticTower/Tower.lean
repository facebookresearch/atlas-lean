/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticTower.Tower

/-!
# Tests of square classes, local splitting and marked extensions
-/

open NumberField NumberField.QuadraticTower.Internal

example : rad 17 ∈ locSq (rationalPrime 2 Nat.prime_two) :=
  rad_loc_dyadic (by decide) (by decide)

example : rad 17 ∉ locSq (rationalPrime 17 (by decide)) := by
  intro h
  have h' := ord_even_of_loc h
  rw [ord_rat_rad (by decide : Nat.Prime 17) (by decide : Nat.Prime 17), ite_eq_left rfl] at h'
  omega

example : radProd ({17, 41} : Finset ℕ) ∉ squares ⊤ := by
  apply radProd_nsq
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl | rfl) <;> decide
  · exact ⟨17, by simp⟩

example : Good ℚ (dyadics ℚ) := good_refl _
