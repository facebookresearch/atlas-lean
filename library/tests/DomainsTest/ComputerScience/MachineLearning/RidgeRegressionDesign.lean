/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.ComputerScience.MachineLearning.RidgeRegressionDesign

/-! # Tests for the sub-Gaussian design and noise of overparameterized ridge regression -/

namespace DomainsTest.ComputerScience.MachineLearning.RidgeRegressionDesign

open MeasureTheory ProbabilityTheory Matrix Domains.ComputerScience.MachineLearning.RidgeRegression

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p : ℕ} {hn : 1 ≤ n} {hnp : n < p}
  {x : Ω → Fin p → ℝ} {X : Ω → Matrix (Fin n) (Fin p) ℝ} {θstar : Fin p → ℝ}
  {ε y : Ω → Fin n → ℝ} {σx vε : ℝ}

-- The observations are the linear signal plus the noise.
example (h : IsSubGaussianDesignAndNoise μ hn hnp x X θstar ε y σx vε) (ω : Ω) :
    y ω = X ω *ᵥ θstar + ε ω :=
  h.2.2.2.2.2.2.1 ω

-- The sub-Gaussian parameter is positive.
example (h : IsSubGaussianDesignAndNoise μ hn hnp x X θstar ε y σx vε) : 0 < σx := by
  obtain ⟨-, -, -, -, -, ⟨_, -, -, -, -, -, -, hsg⟩, -⟩ := h
  exact hsg.1

-- Each noise entry has variance `vε²`, and the design is independent of the noise.
example (h : IsSubGaussianDesignAndNoise μ hn hnp x X θstar ε y σx vε) (k : Fin n) :
    variance (fun ω ↦ ε ω k) μ = vε ^ 2 ∧ IndepFun X ε μ :=
  ⟨h.2.2.2.2.2.2.2.2.2.2.2.2 k, h.2.2.2.2.2.2.2.1⟩

end DomainsTest.ComputerScience.MachineLearning.RidgeRegressionDesign
