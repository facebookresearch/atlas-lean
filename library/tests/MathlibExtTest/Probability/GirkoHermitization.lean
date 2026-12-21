/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GirkoHermitization

/-!
# Tests for Girko's Hermitization identity

The two empirical measures give the same signed logarithmic average. For a double zero
eigenvalue and shift `2`, the potential is `-log 2`, not `-log 4`.
-/

open MeasureTheory WantedExt.Probability.LogarithmicPotential
open WantedExt.Probability.GirkoHermitization

example {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ)
    (hz : (A - z • 1).det ≠ 0) : logarithmicPotential (empiricalEigenvalueMeasure A) z =
      ((-(∫ x, Real.log x ∂(empiricalSingularValueMeasure A z)) : ℝ) : EReal) := by
  obtain ⟨hμ, hν⟩ := girko_hermitization A z hz
  exact hμ.trans (congrArg (fun r : ℝ => (r : EReal)) hν.symm)

example : logarithmicPotential (empiricalEigenvalueMeasure (0 : Matrix (Fin 2) (Fin 2) ℂ)) 2 =
    ↑(-Real.log 2) := by
  have hd : ((0 : Matrix (Fin 2) (Fin 2) ℂ) - (2 : ℂ) • 1).det = (2 : ℂ) ^ 2 := by
    simp [Matrix.det_neg]
  have h := (girko_hermitization (0 : Matrix (Fin 2) (Fin 2) ℂ) 2 (by rw [hd]; norm_num)).1
  rw [h, hd, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, Real.log_pow]
  apply congrArg (fun r : ℝ => (r : EReal))
  ring
