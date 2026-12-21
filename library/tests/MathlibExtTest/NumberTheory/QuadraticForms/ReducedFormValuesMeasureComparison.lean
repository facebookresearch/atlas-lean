/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormValuesMeasureComparison

/-!
# Comparing the values of a reduced form with a continuous measure: API checks
-/

@[expose] public section

open MetaMathlibExt Real MeasureTheory Set

/-- The comparison for `x² + y²` (`a = c = 1`, `b = 0`, `d = 4`) at `x = 2`. -/
example :
    ∫⁻ t in Ioc 0 2, (Measure.sum fun p : ℕ × ℤ =>
        Measure.dirac (((1 : ℤ) : ℝ) * p.2 ^ 2 + ((0 : ℤ) : ℝ) * p.2 * ((p.1 : ℝ) + 1) +
          ((1 : ℤ) : ℝ) * ((p.1 : ℝ) + 1) ^ 2)) (Ioc 0 t) ≤
      ∫⁻ t in Ioc 0 2,
        (ENNReal.ofReal (π / 2) •
            Measure.dirac (√(4 * ((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ) ^ 2) / 2) +
          ENNReal.ofReal (π / √(4 * ((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ) ^ 2)) •
            volume.restrict
              (Ici (√(4 * ((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ) ^ 2) / 2))) (Ioc 0 t) :=
  lintegral_reducedForm_values_le (a := 1) (b := 0) (c := 1) one_pos (by norm_num) le_rfl
    (by norm_num)

#check @lintegral_reducedForm_values_le
