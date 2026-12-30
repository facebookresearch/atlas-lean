/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.BlockAverage

/-! # Exponential averages on the empty block and at two -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments
open scoped BigOperators

example (c : ℕ → ℂ) (P : Finset ℕ) :
    𝔼 w : P → Fin 4, Real.exp (2 * (rootBlock c ∅ w).re) = 1 := by
  simp [rootBlock]

example {m : ℕ} {β : Fin m → ℝ} (hβ : ∀ k, 0 ≤ β k) (α : Fin m → ℝ) :
    (𝔼 w : ({2} : Finset ℕ) → Fin 4, Real.exp (2 * (rootBlock (cutCoeff β α 1) {2} w).re)) ≤
      Real.exp (primeCost β α 1 2) := by
  simpa using expect_exp_sharp hβ α one_pos le_rfl (S := {2}) (by simp [Nat.prime_two])
     (Finset.Subset.refl _)

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
