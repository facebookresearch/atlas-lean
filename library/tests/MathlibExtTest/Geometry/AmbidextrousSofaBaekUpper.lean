/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.AmbidextrousSofaBaekUpper

open MeasureTheory MovingSofa Set
open scoped ENNReal

namespace MathlibExtTest.Geometry.AmbidextrousSofaBaekUpper

example : (1 : ℝ≥0∞) ≤ ambidextrousOptimalArea ∧
    ambidextrousOptimalArea ≤ ENNReal.ofReal ((22196 : ℝ) / 10000) :=
  ⟨one_le_ambidextrousOptimalArea, AmbidextrousSofaWanted.baek_upper⟩

-- The area of this entrance-fitting rectangle exceeds the bound for a full passage.
example : ¬ IsAmbidextrousSofa
    (Complex.measurableEquivRealProd ⁻¹' (Icc (0 : ℝ) (9 / 4) ×ˢ Icc (0 : ℝ) 1)) := by
  intro h
  have harea : volume _ ≤ ambidextrousOptimalArea :=
    le_iSup_of_le _ (le_iSup_of_le h le_rfl)
  have hle := harea.trans AmbidextrousSofaWanted.baek_upper
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv] at hle
  simp only [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, mul_one] at hle
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle
  norm_num at hreal

end MathlibExtTest.Geometry.AmbidextrousSofaBaekUpper
