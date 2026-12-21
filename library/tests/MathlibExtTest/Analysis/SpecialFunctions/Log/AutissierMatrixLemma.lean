/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Log.AutissierMatrixLemma

open Real

-- Corollaire 1.4 from Théorème 1.1, restated.
example {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℕ) (hg : 1 ≤ g) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (ρ : ι → ℝ) (hρ : ∀ σ, 0 < ρ σ) (h : ℝ)
    (hthm : (∑ σ, (π / (6 * min (ρ σ) √(π / (3 * g)) ^ 2) +
          g * log (√(3 / (2 * π ^ 3 * exp 1)) * min (ρ σ) √(π / (3 * g)) * √g))) /
          Fintype.card ι ≤ h) :
    (∑ σ, (1 - ε) * π / (6 * ρ σ ^ 2)) / Fintype.card ι ≤ h + g / 2 * log (2 * π ^ 2 / ε) :=
  Autissier.matrixLemma_of_heightLowerBound g hg hε₀ hε₁ ρ hρ h hthm

-- The constant of Théorème 1.1 for `g = 1`: `log κ = -(1/2) log(2π²) + (1/2) log(3/(πe))`.
example : log (√(3 / (2 * π ^ 3 * exp 1))) =
    -(1 / 2 * log (2 * π ^ 2)) + 1 / 2 * log (3 / (π * exp 1)) := by
  simpa using Autissier.natCast_mul_log_kappa_mul_sqrt 1 le_rfl

-- With `ε = 1/8`, the factor `(1 - ε) π` and the logarithm `log(2π²/ε)` of
-- `GaudronRemond.eightPeriods_constant_le_exp`.
example {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℕ) (hg : 1 ≤ g) (ρ : ι → ℝ)
    (hρ : ∀ σ, 0 < ρ σ) (h : ℝ)
    (hthm : (∑ σ, (π / (6 * min (ρ σ) √(π / (3 * g)) ^ 2) +
          g * log (√(3 / (2 * π ^ 3 * exp 1)) * min (ρ σ) √(π / (3 * g)) * √g))) /
          Fintype.card ι ≤ h) :
    (∑ σ, (1 - 1 / 8) * π / (6 * ρ σ ^ 2)) / Fintype.card ι ≤
      h + g / 2 * log (2 * π ^ 2 / (1 / 8)) :=
  Autissier.matrixLemma_of_heightLowerBound g hg (ε := 1 / 8) (by norm_num) (by norm_num) ρ hρ
    h hthm
