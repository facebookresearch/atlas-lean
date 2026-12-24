/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RogersRamanujanGoldenRatioRogersRamanujanGoldenRatioThetaRelation

open MetaMathlibExt

example :
    let q : ℝ := Real.exp (-Real.pi)
    let ψ : ℝ → ℝ := fun x => ∑' n : ℕ, x ^ (n * (n + 1) / 2)
    let E : ℝ → ℝ := fun x => ∏' n : ℕ, (1 - x ^ (n + 1))
    let τ : ℝ := ψ q - 5 * q ^ 3 * ψ (q ^ 25)
    let ρ : ℝ := ψ q ^ 2 - 5 * q * ψ (q ^ 5) ^ 2
    let g₀ : ℝ := (16 * ψ q ^ 5 - τ * (τ ^ 4 + 5 * τ ^ 2 * ρ + 5 * ρ ^ 2)) / (5 * ψ (q ^ 5))
    let Φ : ℝ := (Real.sqrt 5 + 1) / 2
    let R₁ : ℝ := rogersRamanujanContFracReal q
    let R₂ : ℝ := rogersRamanujanContFracReal (q ^ (4 / 5 : ℝ))
    let U : ℝ := (R₁ * R₂) ^ (5 / 2 : ℝ)
    let V : ℝ := (R₁ / R₂) ^ (5 / 2 : ℝ)
    (Real.sqrt Φ - 1 / Real.sqrt Φ) * (U + 1 / U) +
        (Real.sqrt Φ + 1 / Real.sqrt Φ) * (V - 1 / V) =
      1 / Real.sqrt q * (g₀ / (E q * E (q ^ 5)) ^ 2)
    := by
  simpa only [mul_one, div_one] using
    rogersRamanujan_golden_ratio_theta_relation 1 zero_lt_one

/-- At `t = 2` the second nome is `q' = e^{-π/2}`, distinct from `q = e^{-2π}`. -/
example :
    let q : ℝ := Real.exp (-Real.pi * 2)
    let q' : ℝ := Real.exp (-Real.pi / 2)
    let ψ : ℝ → ℝ := fun x => ∑' n : ℕ, x ^ (n * (n + 1) / 2)
    let E : ℝ → ℝ := fun x => ∏' n : ℕ, (1 - x ^ (n + 1))
    let τ : ℝ := ψ q - 5 * q ^ 3 * ψ (q ^ 25)
    let ρ : ℝ := ψ q ^ 2 - 5 * q * ψ (q ^ 5) ^ 2
    let g₀ : ℝ := (16 * ψ q ^ 5 - τ * (τ ^ 4 + 5 * τ ^ 2 * ρ + 5 * ρ ^ 2)) / (5 * ψ (q ^ 5))
    let Φ : ℝ := (Real.sqrt 5 + 1) / 2
    let R₁ : ℝ := rogersRamanujanContFracReal q
    let R₂ : ℝ := rogersRamanujanContFracReal (q' ^ (4 / 5 : ℝ))
    let U : ℝ := (R₁ * R₂) ^ (5 / 2 : ℝ)
    let V : ℝ := (R₁ / R₂) ^ (5 / 2 : ℝ)
    (Real.sqrt Φ - 1 / Real.sqrt Φ) * (U + 1 / U) +
        (Real.sqrt Φ + 1 / Real.sqrt Φ) * (V - 1 / V) =
      1 / Real.sqrt q * (g₀ / (E q * E (q ^ 5)) ^ 2) :=
  rogersRamanujan_golden_ratio_theta_relation 2 two_pos
