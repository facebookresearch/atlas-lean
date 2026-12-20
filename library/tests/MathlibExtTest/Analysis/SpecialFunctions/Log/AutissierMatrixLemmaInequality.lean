/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Log.AutissierMatrixLemmaInequality

open Real

-- The inequality for `ε = 1/8`, the value used at the end of Gaudron and Rémond's Lemme 8.4.
example (g : ℕ) (hg : 1 ≤ g) {ρ : ℝ} (hρ : 0 < ρ) :
    (1 - 1 / 8) * π / (6 * ρ ^ 2) - (g : ℝ) / 2 * log (2 * π ^ 2 / (1 / 8)) ≤
      π / (6 * min ρ √(π / (3 * g)) ^ 2) +
        g * log (√(3 / (2 * π ^ 3 * exp 1)) * min ρ √(π / (3 * g)) * √g) :=
  Autissier.matrixLemma_inequality g hg (by norm_num) (by norm_num) hρ

-- When `ρ ≤ √(π / (3g))`, the minimum is `ρ` itself.
example (g : ℕ) (hg : 1 ≤ g) {ε ρ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hρ : 0 < ρ)
    (hρg : ρ ≤ √(π / (3 * g))) :
    (1 - ε) * π / (6 * ρ ^ 2) - (g : ℝ) / 2 * log (2 * π ^ 2 / ε) ≤
      π / (6 * ρ ^ 2) + g * log (√(3 / (2 * π ^ 3 * exp 1)) * ρ * √g) := by
  have h := Autissier.matrixLemma_inequality g hg hε₀ hε₁ hρ
  rwa [min_eq_left hρg] at h
