/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.SplitEulerMass

/-!
# Tests for the split-prime mass bounds
-/

open MathlibExt.NumberTheory.SquarefullSums

open NumberField Filter Real

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

include E in
example : ∀ᶠ J : ℕ in atTop, √(J : ℝ) / p ≤
    36 * correction ^ 3 * splitMass p (2 ^ (3 * J)) ^ 2 / classNumber K := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc : 0 < (classNumber K : ℝ) := by exact_mod_cast classNumber_pos K
  filter_upwards [E.class_mass] with J h
  rw [div_le_div_iff₀ hp hc, mul_right_comm (36 * correction ^ 3)]
  exact h
