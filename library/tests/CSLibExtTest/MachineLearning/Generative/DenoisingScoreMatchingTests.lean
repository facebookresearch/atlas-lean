/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Generative.DenoisingScoreMatching
import Mathlib.Probability.Kernel.Basic

/-! # Regression check for the denoising score matching objective -/

namespace CSLibExtTest.MachineLearning.Generative.DenoisingScoreMatching

open Cslib.MachineLearning.ScoreDiffusion
open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A point mass is a valid clean law. For a corruption density independent of the clean point,
shifting the true conditional score by `u` incurs exactly `‖u‖² / 2`, including zero at `u = 0`. -/
example (hd : 0 < d) (z u : E) (ρ : E → ℝ) (hpos : ∀ y, 0 < ρ y) (hρ : ContDiff ℝ 1 ρ)
    (hs : Measurable (logDensityScore ρ))
    [IsProbabilityMeasure (volume.withDensity fun y => ENNReal.ofReal (ρ y))] :
    denoisingScoreMatchingObjective hd (Measure.dirac z) 1 zero_lt_one (fun _ _ => ρ)
      (Kernel.const E (volume.withDensity fun y => ENNReal.ofReal (ρ y)))
      (fun _ => rfl) (fun _ => hpos) (fun _ => hρ)
      (fun y => u + logDensityScore ρ y) (measurable_const.add hs) =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (‖u‖ ^ 2) := by
  simp [denoisingScoreMatchingObjective]

end CSLibExtTest.MachineLearning.Generative.DenoisingScoreMatching
