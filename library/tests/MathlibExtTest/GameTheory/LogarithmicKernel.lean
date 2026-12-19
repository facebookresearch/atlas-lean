/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LogarithmicKernel
import Mathlib.Tactic

/-! # Diagonal atoms, endpoint singularities, and the two angle laws -/

open Set Real MeasureTheory MathlibExt.GameTheory.LogarithmicKernel
open scoped ENNReal

namespace MathlibExtTest.LogarithmicKernel

-- The diagonal really has infinite value; opposite endpoints realize the lower bound -log 2.
example : expectedPayoff (Measure.dirac (1 : ℝ)) (Measure.dirac 1) = ⊤ ∧
    expectedPayoff (Measure.dirac (1 : ℝ)) (Measure.dirac (-1)) = ((-log 2 : ℝ) : EReal) := by
  refine ⟨common_atom_payoff _ _ 1 (by simp) (by simp), ?_⟩
  norm_num [expectedPayoff, kernel, EReal.coe_neg]

-- A shared atom also matters when neither strategy is pure.
example :
    let μ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)
    let ν := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac (-1))
    expectedPayoff μ ν = ⊤ := by
  intro μ ν
  apply common_atom_payoff μ ν 0 <;> norm_num [μ, ν, smul_apply]

-- Even at an endpoint, where cosine has zero derivative, the equalizer pays exactly log 2.
example (y : ℝ) (hy : y = -1 ∨ y = 1) :
    expectedPayoff (cosineLaw 0 π) (Measure.dirac y) = (log 2 : ℝ) ∧
    expectedPayoff (Measure.dirac y) (cosineLaw 0 π) = (log 2 : ℝ) := by
  apply half_circle_equalizer.2.2; rcases hy with rfl | rfl <;> simp

-- Replacing the short angle by a half-circle is not a notational reparameterization:
-- the same pure column strictly lowers the row payoff under the printed law, and this
-- is an improvement over a finite original self-play value.
example : expectedPayoff (cosineLaw (-1) 1) (Measure.dirac (-1)) <
    expectedPayoff (cosineLaw (-1) 1) (cosineLaw (-1) 1) ∧
    expectedPayoff (cosineLaw (-1) 1) (cosineLaw (-1) 1) < ⊤ := by
  obtain ⟨_, upper, neg, lower, finite⟩ := short_angle_deviation
  exact ⟨(upper.trans_lt neg).trans_le lower, finite⟩

end MathlibExtTest.LogarithmicKernel
