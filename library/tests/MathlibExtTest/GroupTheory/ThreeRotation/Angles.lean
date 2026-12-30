/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ThreeRotation.Angles

open Real ThreeRotation

-- The lift for order two works even for a negative odd exponent.
example : ∃ θ a : ℝ, ∃ t : ℤ, 0 < sin θ ∧ sin (2 * θ) = 0 ∧
    -θ = a + t * π ∧ π / 3 < a ∧ a ≤ π / 2 := by
  obtain ⟨θ, a, t, h, h₂, he, _, hi, hl⟩ :=
    exists_angle Nat.prime_two (e := -1) (by simp)
  exact ⟨θ, a, t, h, by simpa using h₂, by simpa using he, hl (by decide), hi⟩
