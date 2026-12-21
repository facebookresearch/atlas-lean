/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.SpectralMLEDiffusivity
import Mathlib.Tactic.NormNum

/-! # Regression checks for cutoff, normalization, and the sign of the reaction correction -/

@[expose] public section

open SpectralDiffusivity

example (lam b : ℕ → ℝ) (α T : ℝ) (x f : ℕ → ℝ → ℝ) : estimate lam b α T 0 x f = 0 := by
  simp [estimate, pairing]

-- One retained mode, λ = 2, contrast zero, T = 1. A constant observed path has self-integral
-- −1/2 at unit volatility; the fitted reaction contributes 3. The unobserved modes are irrelevant.
example : estimate (fun _ ↦ 2) (fun _ ↦ 1) 0 1 1 (fun _ _ ↦ 1)
    (fun k _ ↦ if k = 0 then 3 else 7) = 7 / 4 := by
  norm_num [estimate, energy, pairing, selfIntegral, Finset.sum_range_succ]

-- Scaling the dispersion by two multiplies the quadratic-variation correction by four.
example (x : ℝ → ℝ) (T b : ℝ) :
    selfIntegral (2 * b) T x - selfIntegral b T x = -3 * b ^ 2 * T / 2 := by
  unfold selfIntegral
  ring

end
