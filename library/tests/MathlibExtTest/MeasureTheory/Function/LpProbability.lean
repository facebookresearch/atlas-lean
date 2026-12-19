/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.LpProbability
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Tests: on the Dirac probability measure at `0` on `ℝ`, `∫ |f| ≤ ‖f‖_p`; integration against the
constant weight `1`; and the inclusion of `L²` into `L¹` keeps the function. -/

namespace MathlibExtTest.MeasureTheory.LpProbability

open MathlibExt.MeasureTheory.LpProbability _root_.MeasureTheory
open scoped ENNReal

example (f : Lp ℝ 2 (Measure.dirac (0 : ℝ))) : ∫ x, |f x| ∂Measure.dirac (0 : ℝ) ≤ ‖f‖ :=
  integral_abs_le_norm f

example (f : Lp ℝ 2 (Measure.dirac (0 : ℝ))) :
    weightedIntegral (fun _ => (1 : ℝ)) aestronglyMeasurable_const (C := 1)
      (Filter.Eventually.of_forall fun _ => by simp) f = ∫ x, 1 * f x ∂Measure.dirac (0 : ℝ) :=
  weightedIntegral_apply _ _ _ f

example (f : Lp ℝ 2 (Measure.dirac (0 : ℝ))) :
    (lpInclusion (q := 1) (by norm_num) f : ℝ → ℝ) =ᵐ[Measure.dirac (0 : ℝ)] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (by norm_num))

end MathlibExtTest.MeasureTheory.LpProbability
