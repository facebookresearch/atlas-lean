/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Probability.LogarithmicPotential

/-!
# Tests for the logarithmic potential

The equal mixture of point masses at `1` and `2` has finite, strictly positive logarithmic moment.
These examples exercise all four conclusions of
`WantedExt.Probability.LogarithmicPotential.logarithmicPotential_locallyIntegrable`.
The pointwise exclusion of negative infinity is checked at an atom.
-/

open MeasureTheory
open scoped ENNReal

namespace MathlibExtTest.Probability.LogarithmicPotential

open WantedExt.Probability.LogarithmicPotential

private noncomputable def twoAtoms : Measure ℂ :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac (1 : ℂ) + Measure.dirac (2 : ℂ))

private instance : IsProbabilityMeasure twoAtoms where
  measure_univ := by
    simp only [twoAtoms, one_div, smul_add, add_apply, smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← mul_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma moment_lt_top :
    (∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂twoAtoms) < ⊤ := by
  unfold twoAtoms
  rw [lintegral_smul_measure, lintegral_add_measure]
  simp only [lintegral_dirac]
  exact ENNReal.mul_lt_top (by norm_num)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)

example : 0 < ∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂twoAtoms := by
  unfold twoAtoms
  rw [lintegral_smul_measure, lintegral_add_measure]
  simp only [lintegral_dirac]
  apply ENNReal.mul_pos
  · norm_num
  · apply ne_of_gt
    apply lt_of_lt_of_le _ le_add_self
    apply ENNReal.ofReal_pos.mpr
    apply Real.log_pos
    norm_num

example : (∫⁻ w, (ENNReal.log (ENNReal.ofReal ‖(4 : ℂ) - w‖)).toENNReal
    ∂twoAtoms) < ⊤ :=
  (logarithmicPotential_locallyIntegrable twoAtoms moment_lt_top).1 4

example : logarithmicPotential twoAtoms 2 ≠ ⊥ :=
  (logarithmicPotential_locallyIntegrable twoAtoms moment_lt_top).2.1 2

example : ∀ᵐ z ∂(volume : Measure ℂ), logarithmicPotential twoAtoms z ≠ ⊤ :=
  (logarithmicPotential_locallyIntegrable twoAtoms moment_lt_top).2.2.1

example : LocallyIntegrable
    (fun z => (logarithmicPotential twoAtoms z).toReal) (volume : Measure ℂ) :=
  (logarithmicPotential_locallyIntegrable twoAtoms moment_lt_top).2.2.2

-- The potential of the zero measure is `0 - 0 = 0`.
example (z : ℂ) : logarithmicPotential 0 z = 0 := by
  simp [logarithmicPotential]

end MathlibExtTest.Probability.LogarithmicPotential
