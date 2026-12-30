/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.DensityRestrictedSumsetShift
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics DensityRestrictedSumsetShiftErdosProblem656Wanted

-- The offset is nonnegative already before passing to integers.
example : ∃ B : Set ℕ, B.Infinite ∧ ∃ t : ℕ, ∀ b ∈ B, ∀ c ∈ B, b ≠ c → Even (b + c + t) := by
  have hp : 0 < Set.upperDensity {n : ℕ | Even n} := by
    rw [Set.upperDensity, Nat.hasDensity_even.limsup_eq]
    norm_num
  obtain ⟨B, -, hi, t, h⟩ := exists_restricted_sumset_shift hp
  exact ⟨B, hi, t, h⟩

example (A : Set ℕ) (ha : 0 < A.upperDensity) :
    ∃ B ⊆ A, B.Infinite ∧ ∃ t : ℤ, ∀ b ∈ B, ∀ c ∈ B, b ≠ c →
      ∃ a ∈ A, (a : ℤ) = b + c + t := restrictedSumsetShiftInDenseSet_holds A ha
