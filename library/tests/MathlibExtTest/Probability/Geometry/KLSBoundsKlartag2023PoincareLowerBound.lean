/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Geometry.KLSBoundsKlartag2023PoincareLowerBound
import MathlibExt.Probability.Geometry.KLSPoincareCheeger
import MathlibExt.Probability.Geometry.StdGaussianInverseCheeger
import MathlibExt.Probability.Geometry.UniformInterval

open MeasureTheory MathlibExt.Probability.KLS MathlibExt.Probability.ThinShell

example : ENNReal.ofReal (1 / 9) * inverseCheegerConstant (uniformInterval (Real.sqrt 3)) ^ 2 ≤
    smoothPoincareConstant (uniformInterval (Real.sqrt 3)) :=
  klartag2023_poincare_lower_bound (by decide) uniformInterval_sqrt_three_isIsotropicLogConcave

-- For a standard Gaussian the two comparisons give nonzero, finite bounds.
example {n : ℕ} (hn : 0 < n) :
    let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
    0 < smoothPoincareConstant γ ∧ smoothPoincareConstant γ < ⊤ := by
  intro γ
  have hl := klartag2023_poincare_lower_bound hn (stdGaussian_isotropic_variance n hn).1
  have hu := smoothPoincareConstant_le_four_mul_inverseCheegerConstant_sq γ
  have he : inverseCheegerConstant γ = ENNReal.ofReal (Real.sqrt (Real.pi / 2)) :=
    stdGaussian_inverseCheeger n hn
  rw [stdGaussian_inverseCheeger n hn] at hl
  rw [he] at hu
  exact ⟨lt_of_lt_of_le (by positivity) hl, lt_of_le_of_lt hu (by finiteness)⟩
