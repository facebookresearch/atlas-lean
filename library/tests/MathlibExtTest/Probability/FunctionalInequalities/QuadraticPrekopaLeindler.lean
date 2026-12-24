/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FunctionalInequalities.QuadraticPrekopaLeindler

open MeasureTheory InformationTheory
open scoped ENNReal ContDiff
open MathlibExt.Probability (QuadraticPrekopaLeindler)

namespace MathlibExtTest.Probability.FunctionalInequalities.QuadraticPrekopaLeindler

/-- At a point mass, interpolation only compares the point with itself. -/
example (τ : ℝ) : QuadraticPrekopaLeindler (Measure.dirac (0 : ℝ)) τ := by
  intro t _ _ u v w _ _ _ h
  simpa using h 0 0

/-- At scale four and mass two, both the Fisher coefficient and the mass correction survive. -/
example {m : Measure ℝ} [IsProbabilityMeasure m] (hm : QuadraticPrekopaLeindler m 4)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (hi : Integrable f m)
    (hZ : ∫ x, f x ∂m = 2) :
    ∫⁻ x, ENNReal.ofReal (klFun (f x)) ∂m ≤ ENNReal.ofReal (klFun 2) +
      2 * ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 / ENNReal.ofReal (f x) ∂m := by
  have h := hm.lintegral_klFun_le (by norm_num) hf hp hi
  rwa [hZ, show (4 / 2 : ℝ) = 2 by norm_num, ENNReal.ofReal_ofNat] at h

end MathlibExtTest.Probability.FunctionalInequalities.QuadraticPrekopaLeindler
