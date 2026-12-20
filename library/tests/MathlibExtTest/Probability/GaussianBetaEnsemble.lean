/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GaussianBetaEnsemble

open MathlibExt.Probability.BenArousGuionnetWanted

-- The logarithmic-energy kernel is infinite on the diagonal.
example (x : ℝ) : logEnergyKernel x x = ⊤ := by
  simp [logEnergyKernel]

-- The ensemble is the normalised density measure of the weight.
example (β : ℝ) (hβ : 0 < β) (N : ℕ) :
    betaEnsemble β hβ N = (∫⁻ x, betaEnsembleWeight β N x)⁻¹ •
      MeasureTheory.volume.withDensity (betaEnsembleWeight β N) :=
  rfl
