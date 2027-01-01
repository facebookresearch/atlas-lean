/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ThinShellBoundsKlartagLehec2022WidthBound

open Filter MathlibExt.Probability.ThinShell

-- The comparison gives a single tail without a monotonicity assumption.
example {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    ∀ᶠ n in atTop, thinShellWidth n ≤ ENNReal.ofReal (g n) := by
  obtain ⟨N, _, h⟩ := thinShellWidth_le_of_tendsto_atTop hg
  exact eventually_atTop.mpr ⟨N, h⟩

-- The same constant controls all sufficiently large dimensions.
example : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    thinShellWidth n ≤ ENNReal.ofReal (C * Real.rpow (Real.log n) 4) := by
  obtain ⟨C, hC, N, _, h⟩ := klartagLehec2022_width_bound
  exact ⟨C, hC, eventually_atTop.mpr ⟨N, h⟩⟩
