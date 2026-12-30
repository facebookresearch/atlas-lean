/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Classification.MarginSeparability
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for affine and homogeneous margin separation -/

namespace Cslib.MachineLearning

open MeasureTheory Matrix

private abbrev Line := EuclideanSpace ℝ (Fin 1)

private noncomputable def axis : Line := EuclideanSpace.single 0 1

private theorem norm_axis : ‖axis‖ = 1 := by
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

/-- A negative label at the origin admits margin one at radius zero using offset −1. -/
example : SeparableWithMargin (Measure.dirac ((0 : Line), false)) 1 0 := by
  refine ⟨axis, -1, zero_lt_one, le_rfl, norm_axis, Measure.dirac_apply_of_mem ?_⟩
  simp [Perceptron.sign]

/-- The same point mass admits no homogeneous separator with this margin. -/
example : ¬ HomogeneouslySeparableWithMargin (Measure.dirac ((0 : Line), false)) 1 0 := by
  rintro ⟨u, h⟩
  have he := ((isMarginSeparator_iff_ae _ _ _ _ _).mp h).2.2.2
  norm_num [ae_dirac_eq] at he

/-- The zero vector fails the unit norm test even with a sufficient offset. -/
example : ¬ IsMarginSeparator (Measure.dirac ((0 : Line), false)) 1 0 0 (-1) := by
  intro h
  simpa using h.2.2.1

/-- The positive unit example attains both bounds at equality with offset zero. -/
example : HomogeneouslySeparableWithMargin (Measure.dirac (axis, true)) 1 1 := by
  refine ⟨axis, (isMarginSeparator_iff_ae _ _ _ _ _).mpr
    ⟨zero_lt_one, zero_le_one, norm_axis, ?_⟩⟩
  simp [ae_dirac_eq, Perceptron.sign, axis, EuclideanSpace.single, dotProduct]

end Cslib.MachineLearning
