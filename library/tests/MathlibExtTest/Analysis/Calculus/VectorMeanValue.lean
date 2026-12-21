/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.VectorMeanValue

open Set

-- A scalar comparison curve can be identically zero: there is no division by its speed.
example : ∃ c ∈ Ioo (0 : ℝ) 1, |(0 : ℝ)| * ‖(1 : ℝ) - 0‖ ≤ |(0 : ℝ) - 0| * ‖(1 : ℝ)‖ :=
  exists_abs_mul_norm_sub_le_of_hasDerivAt (f := id) (v := fun _ => 1)
    (g := fun _ => 0) (w := fun _ => 0) zero_lt_one continuousOn_id continuousOn_const
    (fun t _ => hasDerivAt_id t) (fun t _ => hasDerivAt_const t 0)

-- For the identity on a proper interval the witnessed speed bound is sharp.
example : ∃ c ∈ Ioo (0 : ℝ) 2, ‖(2 : ℝ) - 0‖ ≤ (2 - 0) * ‖(1 : ℝ)‖ :=
  exists_norm_sub_le_mul_norm_of_hasDerivAt (f := id) (v := fun _ => 1) (by norm_num)
    continuousOn_id (fun t _ => hasDerivAt_id t)

-- A degenerate segment still has an interior parameter witness.
example : ∃ t ∈ Ioo (0 : ℝ) 1, ‖(3 : ℝ) - 3‖ ≤ ‖(3 : ℝ) - 3‖ :=
  exists_norm_sub_le_norm_fderiv_apply_lineMap (x := (3 : ℝ)) (y := 3) (f := id)
    (A := fun _ => ContinuousLinearMap.id ℝ ℝ) continuousOn_id (fun z _ => hasFDerivAt_id z)
