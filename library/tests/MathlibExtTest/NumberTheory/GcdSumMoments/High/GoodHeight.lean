/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMoments.High.GoodHeight

open Filter MetaMathlibExt
open Complex (I)

example : ∀ᶠ w : ℝ in atTop, ∃ Y ∈ Set.Ioo (w ^ 8) (2 * w ^ 8),
    ∀ t : ℝ, |t| = Y → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 6 →
      w ^ σ * ‖riemannZeta (σ + t * I)‖ ^ 16 ≤ ‖(σ : ℂ) + t * I‖ := by
  simpa [show (4 : ℝ) + 2 = 6 by norm_num] using eventually_exists_zeta_height 4 16
