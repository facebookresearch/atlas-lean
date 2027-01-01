/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MedianTailSymmetrization
import Mathlib.Tactic.NormNum

/-!
# Tests for median-tail symmetrization

The fair sign law attains equality in the symmetrization bound at threshold one.
-/

namespace MathlibExtTest.MedianTailSymmetrization

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The uniform law on `{-1, 1}`. -/
noncomputable def fairSign : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (-1) + Measure.dirac 1)

instance : IsProbabilityMeasure fairSign := ⟨by
  simp [fairSign, ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

private theorem isMedian_fairSign_zero : IsMedian fairSign 0 := by
  refine ⟨?_, ?_⟩ <;>
    norm_num [fairSign, measureReal_def, ENNReal.toReal_inv, ENNReal.inv_two_add_inv_two]

example :
    fairSign.real {x | (1 : ℝ) ≤ |x|} ≤
      2 * (fairSign.prod fairSign).real {p | (1 : ℝ) ≤ |p.1 - p.2|} := by
  simpa using
    (measureReal_abs_sub_median_le_two_mul_prod (m := 0) (t := 1) fairSign
      isMedian_fairSign_zero)

example :
    fairSign.real {x | (-1 : ℝ) ≤ |x|} ≤
      2 * (fairSign.prod fairSign).real {p | (-1 : ℝ) ≤ |p.1 - p.2|} := by
  simpa using
    (measureReal_abs_sub_median_le_two_mul_prod (m := 0) (t := -1) fairSign
      isMedian_fairSign_zero)

example : fairSign.real {x | (1 : ℝ) ≤ |x|} = 1 := by
  norm_num [fairSign, measureReal_def, ENNReal.toReal_inv, ENNReal.inv_two_add_inv_two]

example : (fairSign.prod fairSign).real {p | (1 : ℝ) ≤ |p.1 - p.2|} = 1 / 2 := by
  norm_num [fairSign, measureReal_def, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_add, Measure.add_prod, Measure.dirac_prod_dirac, ENNReal.toReal_add,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.inv_two_add_inv_two]
  rw [show (2⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹ : ℝ≥0∞) = 2⁻¹ by
    rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]]
  norm_num [ENNReal.toReal_inv]

end MathlibExtTest.MedianTailSymmetrization
