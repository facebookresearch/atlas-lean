/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceTwistLimit

/-!
# Additive twists modulo a square
-/

open MathlibExt.Combinatorics.PrimeWalk Filter

example : ∀ᶠ X : ℝ in atTop,
    ‖∑' n : ℕ, (mass X 200 n : ℂ) * ZMod.stdAddChar (1 * (n : ZMod 9))‖ ≤
      3 * X⁻¹ + 2 * (256 ^ 6 * Real.sqrt 2 * ((9 : ℕ) : ℝ) ^ (-(1 / 4) : ℝ)) := by
  filter_upwards [rational_bound, (tendsto_pow_atTop (by decide : 512 ≠ 0)).eventually
    (eventually_ge_atTop ((9 : ℕ) : ℝ))] with X hr hx
  exact hr hx isUnit_one
