/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.FluidMechanics.FreeMolecularFlatPlate
import Mathlib.Tactic.Linarith

/-! Tests for the free-molecular flat-plate coefficients: at zero angle of attack both
coefficients vanish for every speed ratio, because the thermal law `gaussianReal 0 (1 / 2)`
is symmetric and the signed flux `w * |w|` is odd. -/

open MeasureTheory ProbabilityTheory Real
open Domains.Physics.FluidMechanics.FreeMolecularFlatPlate

/-- The odd signed flux integrates to zero under the symmetric thermal law. -/
private theorem integral_odd_gaussian (s : ℝ) :
    ∫ t : ℝ, t / s * |t / s| ∂gaussianReal 0 (1 / 2) = 0 := by
  let f : ℝ → ℝ := fun t => t / s * |t / s|
  have hf (t : ℝ) : f (-t) = -f t := by
    show -t / s * |-t / s| = -(t / s * |t / s|)
    rw [neg_div, abs_neg, neg_mul]
  have hcont : Continuous f := (continuous_id.div_const s).mul (continuous_id.div_const s).abs
  have hmap : (gaussianReal 0 (1 / 2)).map (fun x : ℝ => -x) = gaussianReal 0 (1 / 2) := by
    rw [gaussianReal_map_neg, neg_zero]
  have h1 : ∫ t, f t ∂gaussianReal 0 (1 / 2) = ∫ t, f (-t) ∂gaussianReal 0 (1 / 2) := by
    calc ∫ t, f t ∂gaussianReal 0 (1 / 2)
        = ∫ t, f t ∂(gaussianReal 0 (1 / 2)).map (fun x : ℝ => -x) := by rw [hmap]
      _ = ∫ t, f (-t) ∂gaussianReal 0 (1 / 2) :=
          integral_map measurable_neg.aemeasurable hcont.aestronglyMeasurable
  have h2 : ∫ t, f (-t) ∂gaussianReal 0 (1 / 2) = -∫ t, f t ∂gaussianReal 0 (1 / 2) := by
    simp only [hf]
    exact integral_neg f
  show ∫ t, f t ∂gaussianReal 0 (1 / 2) = 0
  linarith

/-- At zero angle of attack both coefficients vanish, for every momentum transfer factor and
speed ratio. -/
example (κ s : ℝ) : freeMolecularFlatPlateCoefficients κ 0 s = (0, 0) := by
  have h := integral_odd_gaussian s
  simp only [freeMolecularFlatPlateCoefficients, sin_zero, zero_add, cos_zero, mul_zero, mul_one]
  rw [h, mul_zero]
