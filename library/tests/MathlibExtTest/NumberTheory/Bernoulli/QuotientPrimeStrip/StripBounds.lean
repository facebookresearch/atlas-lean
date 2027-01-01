/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.StripBounds

open MathlibExt.NumberTheory.QuotientPrimeStrip
open Finset
open scoped FourierTransform ArithmeticFunction

example {X L : ℝ} {R : ℕ} (a : Scale X L R) :
    42 ≤ X := a.low.trans (a.le_width.trans a.width_le)

example {X L : ℝ} {R : ℕ} {s : Finset ℕ} (a : Scale X L R) (hs : Strip X L s) :
    ‖∑ n ∈ s, (Λ n : ℂ) * (𝐞 (X ^ 2 / n) : ℂ)‖ ≤ X / L ^ 80 := by
  have hr : 1 ≤ (R : ℝ) := by linarith [a.low, a.le_width]
  simpa using a.mangoldt hs le_rfl hr
