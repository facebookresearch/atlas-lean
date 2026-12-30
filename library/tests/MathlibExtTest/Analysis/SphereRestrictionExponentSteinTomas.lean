/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SphereRestrictionExponentSteinTomas

/-!
# Tests for the Stein–Tomas estimate
-/

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.SphereRestrictionExponentWanted

example (f : AmbientSpace → ℂ) (hf : MemLp f 2 surfaceMeasure) (x : AmbientSpace) :
    Integrable (fun y ↦ (Real.fourierChar (-inner ℝ y x) : ℂ) * f y) surfaceMeasure := by
  obtain ⟨_, _, h⟩ := SteinTomasL2Estimate_holds
  exact (h f hf).1 x

example (f : AmbientSpace → ℂ) (hf : MemLp f 2 surfaceMeasure) :
    MemLp (extension f) 4 volume := by
  obtain ⟨C, hC, h⟩ := SteinTomasL2Estimate_holds
  exact (h f hf).2.trans_lt (ENNReal.mul_lt_top hC hf.eLpNorm_lt_top)
