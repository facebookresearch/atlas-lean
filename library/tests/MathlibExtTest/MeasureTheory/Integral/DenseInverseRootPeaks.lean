/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.DenseInverseRootPeaks
import Mathlib.MeasureTheory.Group.Integral

open Set MeasureTheory Real Filter
open scoped ENNReal NNReal

-- The origin is assigned value zero, but both endpoints of the cutoff are included.
example : cutoffInverseRoot 0 = 0 ∧ cutoffInverseRoot (-1) = 1 ∧ cutoffInverseRoot 2 = 0 := by
  norm_num [cutoffInverseRoot, indicator_apply]

-- Translation by one does not change the mass.
example : (∫ x : ℝ, cutoffInverseRoot (x - 1)) = 4 := by
  simpa only [integral_sub_right_eq_self] using integral_cutoffInverseRoot.2

-- Even the levels above 1000 have positive mass inside this fixed bounded interval.
example {d : ℕ → ℝ} (hd : DenseRange d) {w : ℕ → ℝ≥0} (hw : ∀ n, 0 < w n)
    (hs : (∑' n, (w n : ℝ≥0∞)) = 1) :
    0 < volume (Ioo (0 : ℝ) 1 ∩ {x | 1000 < ∑' n, (w n : ℝ) * cutoffInverseRoot (x - d n)}) :=
  (dense_inverseRoot_mixture hd hw hs).2.2 0 1 zero_lt_one 1000

-- The rational mixture has finite mass and no finite upper bound on the open interval (-2,-1).
example (q : ℕ ≃ ℚ) :
    let f := fun x : ℝ ↦ ∑' n : ℕ, ((2 : ℝ)⁻¹) ^ (n + 1) * cutoffInverseRoot (x - q n)
    (∫ x, f x) = 4 ∧ ¬BddAbove (f '' Ioo (-2 : ℝ) (-1)) := by
  obtain ⟨_, hi, hu⟩ := rational_dyadic_inverseRoot_integral q
  refine ⟨hi, ?_⟩
  rintro ⟨T, hT⟩
  obtain ⟨x, hx, hg⟩ := hu (-2) (-1) (by norm_num) T
  exact (not_lt_of_ge (hT (mem_image_of_mem _ hx))) hg
