/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.GIFGaussianTransitions

/-! # Tests for independent Gaussian endpoint thresholding -/

@[expose] public section

open Neuroscience.GIF
open MathlibExt.Probability.ConvexSubGaussianComparisonWantedDavis (standardNormalTail)
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

-- The shared upper-tail integral has the normalization of the standard normal measure.
example (x : ℝ) : (gaussianReal 0 1).real (Ici x) =
    (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in Ici x, Real.exp (-u ^ 2 / 2) := by
  rw [gaussianReal_Ici_eq_standardNormalTail]
  simp only [standardNormalTail, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
    integral_const_mul]

-- A mixed pattern selects an upper tail for one neuron and a lower tail for the other.
example (a b : ℝ) : patternMass (ι := Bool) (fun i ↦ if i then a else b) id =
    standardNormalTail a * (1 - standardNormalTail b) := by
  unfold patternMass
  rw [Fintype.prod_bool]
  simp

-- The empty pattern on a population of zero neurons has all the mass.
example (x : Fin 0 → ℝ) (b : Fin 0 → Bool) : patternMass x b = 1 := by simp [patternMass]

-- Even a never-reset neuron and one that was just reset have the same endpoint probability here.
example (θ : ℝ) (b : Unit → Bool) :
    patternMass (fun _ ↦ θ / Real.sqrt (leakResetVariance none)) b =
      patternMass (fun _ ↦ θ / Real.sqrt (leakResetVariance (some 0))) b := by
  rw [leakResetVariance_eq_one none, leakResetVariance_eq_one (some 0)]
