/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TaperedGaussianProjection
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory
open scoped ENNReal

-- At dimension 4096 the tip is 8 and the MLE lower bound is 32.
-- The selector and the loss are the actual ones in the Gaussian experiment.
example :
    let Q := Measure.pi fun _ : Fin 4095 => gaussianReal 0 1
    let P := (gaussianReal 0 1).prod Q
    let feasible := fun p : ℝ × EuclideanSpace ℝ (Fin 4095) =>
      |p.1| ≤ 8 ∧ ‖p.2‖ ≤ 2 - (2 / (8 : ℝ)) * |p.1|
    let loss := fun (y : ℝ) (z : EuclideanSpace ℝ (Fin 4095))
        (p : ℝ × EuclideanSpace ℝ (Fin 4095)) =>
      (y - p.1) ^ 2 + ‖z - p.2‖ ^ 2
    ∀ M : ℝ → EuclideanSpace ℝ (Fin 4095) → ℝ × EuclideanSpace ℝ (Fin 4095),
      (∀ y z, feasible (M y z) ∧ ∀ p, feasible p → loss y z (M y z) ≤ loss y z p) →
      ENNReal.ofReal 32 ≤ ∫⁻ ω : ℝ × (Fin 4095 → ℝ),
        ENNReal.ofReal (loss 8 0 (M (8 + ω.1) (WithLp.toLp 2 ω.2))) ∂P := by
  intro Q P feasible loss M hM
  have h := (InformationTheory.tapered_gaussian_projection
    (m := 4095) 8 (by norm_num) (by norm_num)).2 M hM
  simpa only [show (8 : ℝ) ^ 2 / 2 = 32 by norm_num] using h
