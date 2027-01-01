/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceMinorSeries

/-!
# The minor arc estimate at the first exponent
-/

open MathlibExt.Combinatorics.PrimeWalk Filter
open scoped ArithmeticFunction.vonMangoldt

example : ∀ᶠ X : ℝ in atTop, ∀ z : ℂ, ‖z‖ = 1 → Minor X z →
    ‖∑' n, twistTerm (1 + step X) z Λ n‖ ≤ 8 * X ^ 8 := by
  filter_upwards [minor_series] with X h
  exact fun _ hz hm => h hz hm le_rfl

example (X : ℝ) : twist X 1 = ↑(∑' n, mass X 200 n) := by
  simp [twist, Complex.ofReal_tsum]
