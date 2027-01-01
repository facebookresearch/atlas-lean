/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.AntibodyCTLHyperbola
import Mathlib.Tactic.NormNum

/-!
# Tests for the antibody–CTL hyperbola

With `λ = 2` and every other parameter `1`, `R₀ = 2`, the coefficients are `A = 2`, `B = -3`,
`C = 1` and `D = 1`, and the curve meets the `ψ`-axis at `ψ₁ = 1/2` and `ψ₂ = 1`.
-/

namespace DomainsTest.Biology.Epidemiology.AntibodyCTLHyperbola

open Domains.Biology.Epidemiology.AntibodyCTLHyperbola

/-- `λ = 2` and every other parameter `1`. -/
noncomputable def P₀ : Params where
  lam := 2
  ρ := 1
  β := 1
  δ := 1
  b := 1
  γ := 1
  f := 1
  ω := 1
  μ := 1
  lam_pos := by norm_num
  ρ_pos := by norm_num
  β_pos := by norm_num
  δ_pos := by norm_num
  b_pos := by norm_num
  γ_pos := by norm_num
  f_pos := by norm_num
  ω_pos := by norm_num
  μ_pos := by norm_num

example : P₀.R0 = 2 := by norm_num [Params.R0, P₀]

example : P₀.coeffA = 2 ∧ P₀.coeffB = -3 ∧ P₀.coeffC = 1 ∧ P₀.coeffD = 1 := by
  norm_num [Params.coeffA, Params.coeffB, Params.coeffC, Params.coeffD, P₀]

/-- On the `ψ`-axis the curve passes through `ψ₁ = δ ω / λ = 1/2` and
`ψ₂ = R₀ / (R₀ - 1) ψ₁ = 1`. -/
example : P₀.hyperbola 0 (1 / 2) = 0 ∧ P₀.hyperbola 0 1 = 0 := by
  norm_num [Params.hyperbola, Params.coeffA, Params.coeffB, Params.coeffC, Params.coeffD, P₀]

/-- At the interior point `α = 2`, `ψ = 1`, where `λ ψ = 2 > δ ω = 1`, the virus level is
`V̂ = (-1 + √9) / 4 = 1/2`, `R₁ = 2/3` and `H(2, 1) = -2 < 0`, on the side `R₁ < 1`. -/
example : P₀.vHat 2 1 = 1 / 2 ∧ P₀.R1 2 1 = 2 / 3 ∧ P₀.hyperbola 2 1 = -2 := by
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hv : P₀.vHat 2 1 = 1 / 2 := by
    simp only [Params.vHat, P₀]
    norm_num [h9]
  refine ⟨hv, ?_, ?_⟩
  · rw [Params.R1, hv]
    norm_num [P₀]
  · norm_num [Params.hyperbola, Params.coeffA, Params.coeffB, Params.coeffC, Params.coeffD, P₀]

end DomainsTest.Biology.Epidemiology.AntibodyCTLHyperbola
