/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440

/-!
# Tests for the sharp liminf of the consecutive lcm count
-/

open MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440Wanted

example : ∃ᶠ x : ℕ in Filter.atTop,
    (lcmCount (fun i => 2 * i + 1) x : ℝ) ≤ (1 + 1 / 10) * Real.sqrt x :=
  maxLiminfLcmCountRatioEqOne_holds.1 _ (by intro i j h; dsimp; omega)
    (fun i => by omega) _ (by norm_num)

example : ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧
    ∀ ε : ℝ, 0 < ε → ∃ᶠ x : ℕ in Filter.atTop,
      (1 - ε) * Real.sqrt x ≤ lcmCount a x ∧
        (lcmCount a x : ℝ) ≤ (1 + ε) * Real.sqrt x := by
  obtain ⟨upper, a, ha, hp, lower⟩ := maxLiminfLcmCountRatioEqOne_holds
  exact ⟨a, ha, hp, fun ε he => (lower ε he).and_frequently (upper a ha hp ε he)⟩
