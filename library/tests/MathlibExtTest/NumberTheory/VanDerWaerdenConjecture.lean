/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.VanDerWaerdenConjecture

/-!
# Tests for van der Waerden's conjecture

`MathlibExt.NumberTheory.VanDerWaerdenConjectureWanted.vanDerWaerdenConjecture.theorem_1` is
applied in degrees three and four, and its bound is unfolded into an eventual inequality with an
existentially quantified constant.
-/

namespace MathlibExtTest.NumberTheory.VanDerWaerdenConjecture

open Filter MathlibExt.NumberTheory.VanDerWaerdenConjectureWanted.vanDerWaerdenConjecture

-- In degree four the exponent `n - 1` is `3`.
example : (fun H ↦ (E 4 H : ℝ)) =O[atTop] (fun H ↦ (H ^ 3 : ℝ)) := by
  simpa using theorem_1 4 (by norm_num)

-- In degree three, from some point on, at most `C H ^ 2` monic integer cubics of height at most
-- `H` have a Galois group other than `S₃`.
example : ∃ C : ℝ, ∀ᶠ H : ℕ in atTop, (E 3 H : ℝ) ≤ C * (H : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := (theorem_1 3 le_rfl).bound
  exact ⟨C, hC.mono fun H h ↦ by simpa using h⟩

end MathlibExtTest.NumberTheory.VanDerWaerdenConjecture
