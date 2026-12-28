/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.HighOrderContact
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Positivity

open Filter RealAnalysis
open scoped Topology

-- In the cubic case the quadratic Peano quotient tends to zero. This does not yield
-- a classical second derivative, even for a continuously differentiable function.
example : ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ Tendsto (fun x => f x / x ^ 2) (𝓝 0) (𝓝 0) ∧
    ¬ DifferentiableAt ℝ (deriv f) 0 := by
  obtain ⟨f, hc, _, _, hbound, hbad⟩ := exists_contDiff_one_high_contact_not_twice 0
  refine ⟨f, hc, squeeze_zero_norm (a := fun x : ℝ => |x|) (fun x => ?_) ?_, hbad⟩
  · rw [Real.norm_eq_abs, abs_div, abs_pow]
    by_cases hx : x = 0
    · simp [hx]
    · rw [div_le_iff₀ (sq_pos_of_pos (abs_pos.mpr hx))]
      simpa only [Nat.zero_add, pow_succ, pow_zero, one_mul, mul_assoc] using hbound x
  · simpa using continuous_abs.tendsto (0 : ℝ)

-- Increasing the exponent to ten leaves the same failure, despite continuity of the first
-- derivative and vanishing value and slope at zero.
example : ∃ f : ℝ → ℝ, Continuous (deriv f) ∧ f 0 = 0 ∧ deriv f 0 = 0 ∧
    (∀ x, |f x| ≤ |x| ^ 10) ∧ ¬ DifferentiableAt ℝ (deriv f) 0 := by
  obtain ⟨f, hc, h0, h1, hbound, hbad⟩ := exists_contDiff_one_high_contact_not_twice 7
  exact ⟨f, (contDiff_one_iff_deriv.mp hc).2, h0, h1, hbound, hbad⟩
