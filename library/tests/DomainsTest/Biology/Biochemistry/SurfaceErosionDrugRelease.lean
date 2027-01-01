/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.SurfaceErosionDrugRelease

open WantedExt.Biology
open scoped NNReal

-- Initially none of the drug has been released.
example (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 3) :
    (surfaceErosionDrugReleaseModel 1 1 1 n one_pos one_pos one_pos hn).1.2.2.2 0 = 0 := by
  rcases hn with rfl | rfl | rfl <;>
    simp [surfaceErosionDrugReleaseModel, Real.pi_ne_zero]

-- With unit dimension and speed, release is complete at and after time one.
example (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 3) (t : ℝ≥0) (ht : 1 ≤ (t : ℝ)) :
    (surfaceErosionDrugReleaseModel 1 1 1 n one_pos one_pos one_pos hn).1.2.2.2 t = 1 := by
  rcases hn with rfl | rfl | rfl <;>
    simp [surfaceErosionDrugReleaseModel, max_eq_right (sub_nonpos.mpr ht)]
