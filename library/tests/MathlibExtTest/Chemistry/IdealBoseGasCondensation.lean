/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Chemistry.IdealBoseGasCondensation

/-! # Endpoint checks for the ideal Bose gas -/

open WantedExt.Chemistry

-- The endpoint of the Bose series is included, not just approached from below.
example : ∑' j : ℕ, (1 : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
    (riemannZeta (3 / 2 : ℂ)).re :=
  (idealBoseGas_condensation 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos).2.2.1

-- At unit volume and unit density the normalization still has a unique negative solution.
example : ∃! μ : ℝ, μ < 0 ∧
    (∑' q : Fin 3 → ℤ, 1 / (Real.exp ((∑ i, (2 * Real.pi * (q i : ℝ)) ^ 2) / 2 - μ) - 1)) = 1 := by
  simpa using ((idealBoseGas_condensation 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos).2.2.2.1
    1 one_pos).2.2.2.2.2
