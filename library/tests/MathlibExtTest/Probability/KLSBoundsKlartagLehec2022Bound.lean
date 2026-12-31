/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.KLSBoundsKlartagLehec2022Bound

open MathlibExt.Probability.KLS MathlibExt.Probability.ThinShell MeasureTheory

-- The same constant and threshold apply to each isotropic log-concave law.
example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), IsIsotropicLogConcave μ →
      inverseCheegerConstant μ ≤ ENNReal.ofReal (C * Real.rpow (Real.log n) 5) := by
  obtain ⟨C, hC, N, hN, h⟩ := klartagLehec2022_bound
  exact ⟨C, hC, N, hN, fun n hn _ hμ => (inverseCheegerConstant_le_dimensional hμ).trans (h n hn)⟩
