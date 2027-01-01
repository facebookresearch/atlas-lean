/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SIRandomTransmissionRateCIR
import Mathlib.Tactic.NormNum

/-!
# Tests for the integrated intensity of a Cox–Ingersoll–Ross transmission rate
-/

namespace DomainsTest.Biology.Epidemiology.SIRandomTransmissionRateCIR

open Set Real
open scoped NNReal
open Domains.Biology.Epidemiology.SIRandomTransmissionRate

-- The rate with `κ = η = σ = 1`.
noncomputable def cirOne : CIRParams where
  κ := 1
  η := 1
  σ := 1
  κ_pos := one_pos
  σ_pos := one_pos

-- Both Riccati coefficients start at `0`.
example (l : Ioo (0 : ℝ) cirOne.criticalRate) : cirOne.B l 0 = 0 ∧ cirOne.A l 0 = 0 :=
  ⟨(cirOne.riccati l).1, (cirOne.riccati l).2.1⟩

-- From `p₀ = η = 1` the mean of `H 1` is `1`, so for the threshold `M = 2` the Chernoff exponent
-- has a unique minimizer, the root of `∂_λ Λ_1(λ) = 2`, as soon as `2 < Λ_1'(λc-)`.
example : (2 : EReal) < ⨆ l, ((cirOne.cumulantSlope 1 1 l : ℝ) : EReal) →
    ∃ l, cirOne.cumulantSlope 1 1 l = 2 ∧
      ∀ l', IsMinOn (cirOne.chernoffExponent 1 1 2) univ l' ↔ l' = l :=
  (cirOne.chernoff_minimizer one_pos zero_le_one one_pos 2).2.2.1 (by
    simp only [cirOne, sub_self, zero_mul, add_zero, NNReal.coe_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    norm_num)

-- The same exponent is strictly convex on `(0, λc)`.
example (x y z : Ioo (0 : ℝ) cirOne.criticalRate) (hxy : x ≠ y) (hz : (z : ℝ) = (x + y) / 2) :
    cirOne.chernoffExponent 1 1 2 z <
      1 / 2 * cirOne.chernoffExponent 1 1 2 x + 1 / 2 * cirOne.chernoffExponent 1 1 2 y :=
  (cirOne.chernoff_minimizer one_pos zero_le_one one_pos 2).1 x y z hxy _ _ (by norm_num)
    (by norm_num) (by norm_num) (by rw [hz]; ring)

end DomainsTest.Biology.Epidemiology.SIRandomTransmissionRateCIR
