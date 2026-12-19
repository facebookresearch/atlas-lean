/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomSignPolynomialMax

/-!
# Tests for the maximum of a sign polynomial
-/

open MathlibExt.Probability.RandomSignPolynomialMaxErdosProblem523Wanted

example {Ω : Type*} (ε : ℕ → Ω → ℝ) (ω : Ω) : signPolynomialMax ε ω 0 = |ε 0 ω| := by
  let : Nonempty (Metric.sphere (0 : ℂ) 1) := ⟨⟨1, by simp⟩⟩
  simp [signPolynomialMax, Real.norm_eq_abs]

example : randomSignPolynomialMaxAsymptotic := randomSignPolynomialMaxAsymptotic_holds
