/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.QuasimorphismCommutatorLength

/-!
# Quasimorphisms and commutator length: the integers
-/

open MathlibExt.GroupTheory.QuasimorphismDefectWanted Multiplicative

private theorem isQuasimorphism_cast :
    IsQuasimorphism fun g : Multiplicative ℤ => ((toAdd g : ℤ) : ℝ) :=
  isQuasimorphism_iff.2 ⟨0, fun g h => by simp⟩

-- In the integers, some multiple of the generator is not a sum of at most `k` commutators.
example (k : ℕ) : ∃ m : ℕ, ∀ l : List (Multiplicative ℤ × Multiplicative ℤ), l.length ≤ k →
    (l.map fun q => q.1 * q.2 * q.1⁻¹ * q.2⁻¹).prod ≠ ofAdd 1 ^ m :=
  isQuasimorphism_cast.exists_pow_not_prod_commutators
    (fun R => (exists_nat_gt R).imp fun m hm => by simpa using hm) k

-- The square is not a quasimorphism.
example : ¬ IsQuasimorphism fun g : Multiplicative ℤ => ((toAdd g : ℤ) : ℝ) ^ 2 := by
  rw [isQuasimorphism_iff]
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have h := (le_abs_self _).trans (hC (ofAdd (m : ℤ)) (ofAdd 1))
  simp only [toAdd_mul, toAdd_ofAdd, Int.cast_add, Int.cast_natCast, Int.cast_one] at h
  nlinarith [Nat.cast_nonneg (α := ℝ) m]
