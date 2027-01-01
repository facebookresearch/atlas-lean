/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BeardwoodHaltonHammersleyConstantGaudioJaillet2020LowerBoundHolds

/-!
# Tests for the Gaudio–Jaillet lower bound

These examples use `gaudioJaillet2020LowerBound_holds` and draw concrete consequences.
-/

open MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted

/-- The proved statement unfolds to the numerical bound $0.6277 \le \beta_2$. -/
example : (6277 : ℝ) / 10000 ≤ β₂ :=
  gaudioJaillet2020LowerBound_holds

/-- The bound strictly improves the classical lower bound $5/8 \le \beta_2$. -/
example : (5 : ℝ) / 8 < β₂ := by
  have h : (6277 : ℝ) / 10000 ≤ β₂ := gaudioJaillet2020LowerBound_holds
  linarith

/-- The constant exceeds $5/8$ by at least $0.0027$. -/
example : (5 : ℝ) / 8 + 27 / 10000 ≤ β₂ := by
  have h : (6277 : ℝ) / 10000 ≤ β₂ := gaudioJaillet2020LowerBound_holds
  linarith

/-- The constant $C_{12}$, which is $\beta_2$ by definition, satisfies the same bound. -/
example : (6277 : ℝ) / 10000 ≤ C₁₂ :=
  gaudioJaillet2020LowerBound_holds

/-- In particular the BHH constant of the unit square is positive. -/
example : 0 < β₂ :=
  lt_of_lt_of_le (by norm_num) gaudioJaillet2020LowerBound_holds
