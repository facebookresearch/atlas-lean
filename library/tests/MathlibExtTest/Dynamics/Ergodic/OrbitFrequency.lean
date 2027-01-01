/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ergodic.OrbitFrequency

open Filter MeasureTheory MathlibExt.Dynamics.Ergodic

-- At a fixed point the lower bound can be attained at every positive length.
example : ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧ Ergodic id μ ∧
    1 ≤ ∫ _ : Bool, (1 : ℝ) ∂μ ∧ ∀ᵐ x ∂μ, MapClusterPt x atTop (fun _ : ℕ => true) := by
  have h : ∃ᶠ n in atTop, (1 : ℝ) ≤ birkhoffAverage ℝ id (fun _ : Bool => (1 : ℝ))
      (n + 1) true := Frequently.of_forall fun n => by
    simp [birkhoffAverage, birkhoffSum, inv_mul_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)]
  simpa using exists_ergodic_of_frequently_le_birkhoffAverage continuous_id
    (BoundedContinuousFunction.const Bool 1) h
