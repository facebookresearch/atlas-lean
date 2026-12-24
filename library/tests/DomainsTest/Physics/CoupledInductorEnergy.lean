/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.CoupledInductorEnergy
import Mathlib.Tactic.NormNum

/-! # Tests for the energy of two coupled inductors

With `L₁ = 2` and `L₂ = 8`, the mutual inductance `M = 3` gives a positive definite energy with
coupling coefficient `3 / 4`, while `M = 4`, where `M ^ 2 = L₁ * L₂`, gives an energy that is
nonnegative but vanishes at the nonzero currents `(-2, 1)`. -/

open Real WantedExt.Physics

namespace DomainsTest.Physics.CoupledInductorEnergy

-- `M = 3`: every nonzero pair of currents stores positive energy.
example : ∀ I₁ I₂ : ℝ, (I₁, I₂) ≠ (0, 0) →
    0 < 1 / 2 * 2 * I₁ ^ 2 + 1 / 2 * 8 * I₂ ^ 2 + 3 * I₁ * I₂ :=
  ((coupledInductors_energy 2 8 3).1).2 (by norm_num)

-- `M = 3`: the coupling coefficient is strictly between `-1` and `1`, and here equals `3 / 4`.
example : ∃ k : ℝ, -1 < k ∧ k < 1 ∧ (3 : ℝ) = k * √(2 * 8) :=
  ((coupledInductors_energy 2 8 3).2.2.2.1 (by norm_num)).2

example : (3 : ℝ) = 3 / 4 * √(2 * 8) := by
  rw [show (2 : ℝ) * 8 = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  norm_num

-- `M = 4`: the energy is nonnegative for all currents.
example : ∀ I₁ I₂ : ℝ, 0 ≤ 1 / 2 * 2 * I₁ ^ 2 + 1 / 2 * 8 * I₂ ^ 2 + 4 * I₁ * I₂ :=
  ((coupledInductors_energy 2 8 4).2.2.2.2).2 (by norm_num)

-- `M = 4`: it is not positive definite, and the currents `(-2, 1)` store no energy.
example : ¬ ∀ I₁ I₂ : ℝ, (I₁, I₂) ≠ (0, 0) →
    0 < 1 / 2 * 2 * I₁ ^ 2 + 1 / 2 * 8 * I₂ ^ 2 + 4 * I₁ * I₂ := fun h =>
  absurd ((coupledInductors_energy 2 8 4).1.1 h).2 (by norm_num)

example : 1 / 2 * 2 * (-2 : ℝ) ^ 2 + 1 / 2 * 8 * 1 ^ 2 + 4 * (-2) * 1 = 0 := by norm_num

end DomainsTest.Physics.CoupledInductorEnergy
