/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.VinogradovMeanValue.Broad

open scoped BigOperators
open VinogradovMeanValue.Broad

-- At P = 2 the other summand has exponent zero, even if it vanishes.
example (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ z : Bool → ℂ,
    ‖z true + z false‖ ^ 2 ≤ (1 + δ) ^ 2 * (‖z true‖ ^ 2 + ‖z false‖ ^ 2) +
      C * (‖z true‖ ^ 2 + ‖z false‖ ^ 2) := by
  simpa [Fintype.univ_bool] using broad_narrow Bool 2 le_rfl δ hδ

-- At r = 1 the bound gives a factor of two for a pair of functions.
example (Ω : Type) [Fintype Ω] [Nonempty Ω] (g : Ω → ℝ) (hg : ∀ w, 0 ≤ g w)
    (z : Bool → Ω → ℂ) :
    (𝔼 w, g w * ‖z true w + z false w‖) ≤
      2 * ((𝔼 w, g w * ‖z true w‖) + 𝔼 w, g w * ‖z false w‖) := by
  simpa [Fintype.univ_bool] using grouped Bool Ω 1 le_rfl g hg z
