/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannSliceIntegral

/-!
# Integrate over a half interval

Pair the integral of the slices over the second half of the unit interval
with a fixed spatial test.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

example {U : Set (E 1)} (u : SpaceTimeL2 U 1) (v : ScalarL2 U) :
    (∫ t in Ioo (1 / 2) 1, ⟪v, slice u t⟫) =
      ⟪v, ∫ t in Ioo (1 / 2) 1, slice u t⟫ :=
  integral_inner ((slice_integrable u).mono_measure
    (Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl)) _
