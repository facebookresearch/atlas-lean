/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.SaturatedGammaMixture
import Mathlib.Tactic.NormNum

/-! # Tests for the truncated gamma mixture -/

open MeasureTheory ProbabilityTheory.SaturatedGammaMixture
open Set
open scoped ENNReal Interval

-- Downstream modules can recover the defining formulas without private declarations.
example (a b : ℝ) : lowerGamma a b =
    ∫ x in (0 : ℝ)..b, Real.exp (-x) * x ^ (a - 1) := rfl

example (a b : ℝ) : endpointMass a b =
    b ^ a / (b ^ a + lowerGamma a b * (b - a) * Real.exp b) := rfl

example (a b : ℝ) (m : ℕ) : continuousMoment a b m =
    lowerGamma (a + m) b / (lowerGamma a b * b ^ m) := rfl

example (a b : ℝ) (m : ℕ) : moment a b m =
    (1 - endpointMass a b) * continuousMoment a b m + endpointMass a b := rfl

example (a b : ℝ) (f : ℝ → ℝ) : expectation a b f =
    (1 - endpointMass a b) *
      ((∫ x in (0 : ℝ)..b, Real.exp (-x) * x ^ (a - 1) * f (x / b)) / lowerGamma a b) +
    endpointMass a b * f 1 := rfl

example (a b : ℝ) : continuousLaw a b =
    (ENNReal.ofReal (lowerGamma a b))⁻¹ • Measure.map (fun x : ℝ => x / b)
      ((volume.restrict (Ioc 0 b)).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-x) * x ^ (a - 1)))) := by
  rw [continuousLaw_def]

example (a b : ℝ) : law a b =
    ENNReal.ofReal (1 - endpointMass a b) • continuousLaw a b +
      ENNReal.ofReal (endpointMass a b) • Measure.dirac 1 := by
  rw [law_def]

-- The endpoint is an atom of strictly intermediate weight.
example : endpointMass 1 2 ∈ Ioo (0 : ℝ) 1 :=
  endpointMass_mem_Ioo (by norm_num) (by norm_num)

example : moment 1 2 0 = 1 := moment_zero (by norm_num) (by norm_num)
example : moment 1 2 1 = (1 : ℝ) / 2 := moment_one (by norm_num) (by norm_num)

-- The atom correction is present in the second moment but vanishes in the first.
example : moment 1 2 2 = (1 : ℝ) / 2 - (1 / 2 : ℝ) * endpointMass 1 2 := by
  have h := moment_succ (a := 1) (b := 2) (by norm_num) (by norm_num) 1
  rw [moment_one (by norm_num) (by norm_num)] at h
  norm_num at h ⊢
  exact h

example : IsProbabilityMeasure (law 1 2) :=
  isProbabilityMeasure_law (by norm_num) (by norm_num)

example : law 1 2 ({1} : Set ℝ) = ENNReal.ofReal (endpointMass 1 2) :=
  law_one (by norm_num)

example : (∫ x, x ∂law 1 2) = (1 : ℝ) / 2 := by
  have h := integral_pow_law (a := 1) (b := 2) (by norm_num) (by norm_num) 1
  simpa only [pow_one, moment_one (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
    using h
