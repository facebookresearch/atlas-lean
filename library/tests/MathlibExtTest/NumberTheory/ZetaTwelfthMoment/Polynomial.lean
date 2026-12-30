/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Polynomial

open MetaMathlibExt.ZetaTwelfthMoment Finset Complex

-- Use the explicit positive phase and the full interval, without the packet machinery.
example : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    (∫ t in T / 2..3 * T, ‖∑ n ∈ Icc 1 ⌊64 * T⌋₊,
      (-1 : ℂ) ^ n * ↑(cutoff (n / (32 * T)) / Real.sqrt n) *
      cexp (↑(t * Real.log n) * I)‖ ^ 12) ≤ C * T ^ 2 * Real.log T ^ 16 := by
  simpa only [polynomial_eq, term, coeff] using polynomial_twelfth_moment_le_log
