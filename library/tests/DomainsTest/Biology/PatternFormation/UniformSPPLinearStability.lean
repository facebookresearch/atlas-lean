/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PatternFormation.UniformSPPLinearStability
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Tests for the uniform SPP linear stability model -/

namespace DomainsTest.Biology.UniformSPPLinearStability

open Domains.Biology.PatternFormation.UniformSPPLinearStability

-- The zero mode does not grow, whatever the weight and the memory multiplier.
example (ρ₀ ζ c₁ η γ μ : ℝ) (W D : ℝ → ℝ) : modeGrowth ρ₀ ζ c₁ η γ μ W D 0 = 0 := by
  simp [modeGrowth]

-- With a constant transform, noise lowers the interaction weight: `1 - exp (-δ k²) ≤ δ k²`.
example (δ : ℝ) (hδ : 0 < δ) (k : ℝ) :
    noisyWeight δ (fun _ => 1) k ≤ noiselessWeight (fun _ => 1) k := by
  simp only [noisyWeight, noiselessWeight, one_pow, mul_one]
  rw [div_le_iff₀ hδ]
  have := Real.add_one_le_exp (-δ * k ^ 2)
  nlinarith

-- First order has no memory term, and the non-periodic wave numbers are all of `ℝ`.
example (ρ₀ ζ η γ : ℝ) (φhat : ℝ → ℝ) (k : ℝ) : memoryMultiplier false ρ₀ ζ η γ φhat k = 0 := rfl
example : waveNumbers false = Set.univ := by simp [waveNumbers]

end DomainsTest.Biology.UniformSPPLinearStability
