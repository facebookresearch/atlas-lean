/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GaussianThresholdErrorExponents
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

example :
    let P := fun (n : ℕ) (m : ℝ) =>
      Measure.pi fun _ : Fin n => gaussianReal m 1
    let R := fun n : ℕ => {x : Fin n → ℝ | 1 < (∑ i, x i) / (n : ℝ)}
    Tendsto (fun n : ℕ => -Real.log ((P n 0).real (R n)) / (n : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto (fun n : ℕ => -Real.log ((P n 3).real (R n)ᶜ) / (n : ℝ))
      atTop (𝓝 (2 : ℝ)) := by
  intro P R
  have h := InformationTheory.gaussian_threshold_error_exponents 3 1
    (by norm_num) (by norm_num)
  simpa only [show (1 : ℝ) ^ 2 / 2 = 1 / 2 by norm_num,
    show ((3 : ℝ) - 1) ^ 2 / 2 = 2 by norm_num] using h.2
