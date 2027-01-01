/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Geometry.KLSPoincareCheeger
import MathlibExt.Probability.Geometry.KLSSubpolynomialBound

open MeasureTheory
open scoped ENNReal
open MathlibExt.Probability.ThinShell
open MathlibExt.Probability.KLS

-- The dimensional KLS constant is finite in every sufficiently large dimension.
example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → dimensionalKlsConstant n < ⊤ := by
  obtain ⟨_, _, N, _, h⟩ := chen2021_bound
  exact ⟨N, fun n hn => (h n hn).trans_lt ENNReal.ofReal_lt_top⟩

-- One constant and one threshold serve all isotropic log-concave measures: with Cheeger's
-- inequality the bound controls all their smooth Poincaré constants.
example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), IsIsotropicLogConcave μ →
      smoothPoincareConstant μ ≤
        4 * ENNReal.ofReal (Real.exp (C * √(Real.log n) * Real.log (Real.log n))) ^ 2 := by
  obtain ⟨C, hC, N, _, h⟩ := chen2021_bound
  refine ⟨C, hC, N, fun n hn μ hμ => (poincare_cheeger_upper_bound hμ).trans ?_⟩
  gcongr
  exact (inverseCheegerConstant_le_dimensional hμ).trans (h n hn)
