/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormMeasuresTransforms

/-!
# Transforms of the measures of the first example: API checks
-/

@[expose] public section

open MetaMathlibExt Real MeasureTheory Set

/-- For `x² + y²` (`d = 4`), the transform `μ̂'(2)` in the theorem's unsimplified form
`(π/2) · (2/(2 - 1)) · (√4/2)^{-2}` (which equals `π`; that simplification is not checked here). -/
example :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-(2 : ℂ))
        ∂(ENNReal.ofReal (π / 2) •
            Measure.dirac (√(4 * ((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ) ^ 2) / 2) +
          ENNReal.ofReal (π / √(4 * ((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ) ^ 2)) •
            volume.restrict
              (Ici (√(4 * ((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ) ^ 2) / 2))) =
      π / 2 * (2 / (2 - 1)) *
        ((√(4 * ((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ) ^ 2) / 2 : ℝ) : ℂ) ^ (-(2 : ℂ)) :=
  ((reducedForm_measures_transforms (a := 1) (b := 0) (c := 1) one_pos (by norm_num) le_rfl).2
    2 (by norm_num)).2

#check @reducedForm_measures_transforms
