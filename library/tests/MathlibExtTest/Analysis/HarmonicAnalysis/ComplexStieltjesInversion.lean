/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.HarmonicAnalysis.ComplexStieltjesInversion

/-!
# Point masses in two-sided Stieltjes inversion
-/

open MeasureTheory Filter Real Set
open scoped Topology
open MathlibExt.MeasureTheory.ComplexMeasure MathlibExt.MeasureTheory.VectorMeasure

example (t : ℝ) (c z : ℂ) (hz : z.im ≠ 0) :
    stieltjesTransform (VectorMeasure.dirac t c) z = ((t : ℂ) - z)⁻¹ * c := by
  simp [stieltjesTransform, stieltjesKernel, hz]

example (μ : ComplexMeasure ℝ) (x : ℝ) : stieltjesTransform μ x = 0 := by
  simp [stieltjesTransform, stieltjesKernel]

-- An imaginary mass at the left endpoint contributes half its complex value.
example :
    let F := stieltjesTransform (VectorMeasure.dirac 0 Complex.I)
    Tendsto (fun y : ℝ ↦ (2 * (π : ℂ) * Complex.I)⁻¹ * ∫ x in (0 : ℝ)..1,
      F (x + y * Complex.I) - F (x - y * Complex.I)) (𝓝[>] 0) (𝓝 (Complex.I / 2)) := by
  have h := (two_sided_stieltjes_inversion (VectorMeasure.dirac 0 Complex.I)).1 0 1 zero_lt_one
  simpa [div_eq_mul_inv, mul_comm] using h
