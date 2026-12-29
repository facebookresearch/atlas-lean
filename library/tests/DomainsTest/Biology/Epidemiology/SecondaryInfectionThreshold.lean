/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SecondaryInfectionThreshold

/-! # Tests for `Domains.Biology.Epidemiology.SecondaryInfectionThreshold` -/

namespace DomainsTest.Biology.Epidemiology.SecondaryInfectionThreshold

open Domains.Biology.Epidemiology.SecondaryInfectionThreshold

/-- `₀F₁(a; 0) = 1` for `a > 0`. -/
example {a : ℝ} (ha : 0 < a) : hyp0F1 a 0 = 1 := by
  have hΓ : Complex.Gamma (a : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using ha)
  simp [hyp0F1, Complex.regularizedHGFun_zero, Complex.regularizedHGFunCoeff, hΓ]

/-- The production kernel is linear in the connectivity. -/
example (β₁ ρ₁ β₂ ρ₂ c t' t : ℝ) :
    productionKernel β₁ ρ₁ β₂ ρ₂ c t' t = c * productionKernel β₁ ρ₁ β₂ ρ₂ 1 t' t := by
  simp only [productionKernel]
  ring

/-- The production kernel is positive for positive rates and connectivity. -/
example {β₁ ρ₁ β₂ ρ₂ c : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < ρ₁) (h₃ : 0 < β₂) (h₄ : 0 < ρ₂) (hc : 0 < c)
    (t' t : ℝ) : 0 < productionKernel β₁ ρ₁ β₂ ρ₂ c t' t := by
  unfold productionKernel
  have : 0 < (if t' ≤ t then Real.exp (-β₁ * t + (β₁ - ρ₁) * t')
      else Real.exp ((β₂ + ρ₁ + ρ₂) * t - (β₂ + 2 * ρ₁ + ρ₂) * t')) := by
    split_ifs <;> exact Real.exp_pos _
  positivity

/-- With `β₁ = β₂ = 2` and `ρ₁ = ρ₂ = 1` (`α = 2`, `φ = 1`), the critical equation in the rates is
the critical equation in `α` and `φ`. -/
example (x : ℝ) :
    SatisfiesCriticalEquation 2 1 2 1 x ↔ SatisfiesCriticalEquationAlphaPhi 2 1 x :=
  satisfiesCriticalEquation_iff_alphaPhi one_pos one_pos two_pos one_pos (by norm_num)
    (by norm_num) (by norm_num)

end DomainsTest.Biology.Epidemiology.SecondaryInfectionThreshold
