/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannSliceActions

/-!
# Doubled fields

Compute a doubled slice in two ways and apply a multiplier to a zero difference.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

example {U : Set (E 2)} (u : SpaceTimeL2 U 1) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 1), slice ((2 : ℝ) • u) t = slice u t + slice u t := by
  filter_upwards [slice_smul (2 : ℝ) u] with t ht
  rw [ht, two_smul]

example {U : Set (E 2)} (A : Multiplier U 1) (u : SpaceTimeL2 U 1) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 1), slice (A.act (u - u)) t = 0 := by
  filter_upwards [A.norm_slice (u - u), slice_sub u u] with t ht he
  rw [he, sub_self (slice u t), norm_zero, mul_zero] at ht
  exact norm_le_zero_iff.mp ht
