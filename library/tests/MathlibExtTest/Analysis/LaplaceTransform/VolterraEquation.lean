/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LaplaceTransform.VolterraEquation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for Volterra integral equations with a convolution kernel

* With the zero kernel, the forcing itself is the solution.
* With forcing `1` and kernel `1`, the exponential function is a solution.
* With forcing `1` and kernel `1`, the constant `1` is not a solution.
-/

open MeasureTheory MathlibExt.Analysis.LaplaceTransform

namespace MathlibExtTest.Analysis.LaplaceTransform.VolterraEquation

example (f : ℝ → ℝ) : SolvesVolterraConvolutionEquation f (fun _ => 0) f :=
  fun t _ => ⟨by simp, by simp⟩

example : SolvesVolterraConvolutionEquation (fun _ => 1) (fun _ => 1) Real.exp := by
  intro t _
  refine ⟨by simp, ?_⟩
  simp [integral_exp]

example : ¬ SolvesVolterraConvolutionEquation (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
  intro h
  have := (h 1 zero_le_one).2
  norm_num at this

end MathlibExtTest.Analysis.LaplaceTransform.VolterraEquation
