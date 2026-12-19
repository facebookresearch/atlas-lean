/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CalibratedSpikePoissonCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

example (C : ℝ) (hC : 0 < C) (m : ℕ → ℕ) (p : ℕ → I)
    (hm : ∀ n, 1 < m n)
    (hgrowth : Tendsto (fun n : ℕ => Real.log (m n : ℝ) / (n : ℝ))
      atTop (𝓝 (2 * C)))
    (hfixed : ∀ n : ℕ,
      (p n : ℝ) * Real.log ((p n : ℝ) * (m n : ℝ)) +
        (1 - (p n : ℝ)) * Real.log ((1 - (p n : ℝ)) / (1 - 1 / (m n : ℝ))) = C) :
    Tendsto (fun n : ℕ => (1 - (p n : ℝ)) ^ n)
      atTop (𝓝 (Real.exp (-(1 / 2 : ℝ)))) := by
  have hcal : Tendsto (fun n : ℕ =>
      (p n : ℝ) * Real.log ((p n : ℝ) * (m n : ℝ)) +
        (1 - (p n : ℝ)) * Real.log ((1 - (p n : ℝ)) / (1 - 1 / (m n : ℝ))))
      atTop (𝓝 (((1 / 2 : ℝ≥0) : ℝ) * (2 * C))) := by
    have heq : ((1 / 2 : ℝ≥0) : ℝ) * (2 * C) = C := by push_cast; ring
    rw [heq]
    exact tendsto_const_nhds.congr (fun n => (hfixed n).symm)
  have h := (InformationTheory.calibrated_spike_poisson_count m p (2 * C) (1 / 2)
    (by positivity) hm hgrowth hcal).2 0
  simpa [binomial_real_singleton, poissonMeasure_real_singleton] using h
